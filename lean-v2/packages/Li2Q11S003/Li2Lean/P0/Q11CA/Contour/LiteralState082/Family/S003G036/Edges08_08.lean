/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082P08U : Rat := ((84668036522104007399 : Rat) / 82178501983928005000)
def q11EdgeS003G036082P08LogArgument : Rat := ((8829377170533092046974753770095046745201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082P08AtanArgument : Rat := ((12095433788872001057 : Rat) / 5821670918750000000)
theorem q11EdgeS003G036082P08U_exact : q11EdgeS003G036082X - pinnedEdge 8 = q11EdgeS003G036082P08U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (40 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (84668036522104007399 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 8) = N3.frac (84668036522104007399) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P08U = N3.frac (84668036522104007399) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (84668036522104007399 : Int) * 82178501983928005000 = (84668036522104007399 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 8) = q11EdgeS003G036082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P08LogArgument_exact : q11EdgeS003G036082P08U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P08LogArgument := by
  have hBridge1 : q11EdgeS003G036082P08U = N3.frac (84668036522104007399) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84668036522104007399 : Int) * (84668036522104007399 : Int) * (6753306188322459053755329023280025000000 : Int) = (7168676408508338060998191270095046745201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082P08U * q11EdgeS003G036082P08U) = N3.frac (7168676408508338060998191270095046745201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08U ^ 2) = (q11EdgeS003G036082P08U * q11EdgeS003G036082P08U) := pow_two q11EdgeS003G036082P08U
  have hBridge8 : (q11EdgeS003G036082P08U ^ 2) = N3.frac (7168676408508338060998191270095046745201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7168676408508338060998191270095046745201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (8829377170533092046974753770095046745201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P08U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P08LogArgument = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8829377170533092046974753770095046745201 : Int) * 6753306188322459053755329023280025000000 = (8829377170533092046974753770095046745201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P08U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P08AtanArgument_exact : q11EdgeS003G036082P08U / q11EdgeS003G036082Y = q11EdgeS003G036082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P08U = N3.frac (84668036522104007399) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84668036522104007399 : Int) * 16435700396785601 * (5821670918750000000 : Int) = (12095433788872001057 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P08U / q11EdgeS003G036082Y) = N3.frac (12095433788872001057) (5821670918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P08AtanArgument = N3.frac (12095433788872001057) (5821670918750000000) := rfl
  have hInt10 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12095433788872001057 : Int) * 5821670918750000000 = (12095433788872001057 : Int) * 5821670918750000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P08U / q11EdgeS003G036082Y) = q11EdgeS003G036082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P08LogK : Int := 0
def q11EdgeS003G036082P08LogDown : Rat := ((718759270963 : Rat) / 549755813888)
def q11EdgeS003G036082P08LogUp : Rat := ((1437518541927 : Rat) / 1099511627776)
def q11EdgeS003G036082P08LogY : Rat := ((169003457075 : Rat) / 1268515084851)
theorem q11EdgeS003G036082P08LogK_exact : logRed q11EdgeS003G036082P08LogArgument = q11EdgeS003G036082P08LogK := by
  have hBridge1 : q11EdgeS003G036082P08LogArgument = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1589836758720071951991948552215156705199 : Int) * 8829377170533092046974753770095046745201 + (2078577216977071409396168455615279554241 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P08LogArgument.num = (8829377170533092046974753770095046745201 : Int) ∧ q11EdgeS003G036082P08LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (-1589836758720071951991948552215156705199) (2078577216977071409396168455615279554241) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8829377170533092046974753770095046745201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8829377170533092046974753770095046745201 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8829377170533092046974753770095046745201 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8829377170533092046974753770095046745201 : Int) * 1 * (6753306188322459053755329023280025000000 : Int) = (8829377170533092046974753770095046745201 : Int) * 6753306188322459053755329023280025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P08LogArgument / pow2z (0 : Int)) = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (8829377170533092046974753770095046745201 : Int) * 3 ≤ (4 : Int) * 6753306188322459053755329023280025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525093241690560074097054782834959764397 rfl
  have hBridge42 : (q11EdgeS003G036082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt45 : (2 : Int) * 6753306188322459053755329023280025000000 ≤ (8829377170533092046974753770095046745201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12981519134954358033413603263725090235603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8829377170533092046974753770095046745201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G036082P08LogDown_exact : rdn (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK) = q11EdgeS003G036082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogArgument = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8829377170533092046974753770095046745201 : Int) * 1 * (6753306188322459053755329023280025000000 : Int) = (8829377170533092046974753770095046745201 : Int) * 6753306188322459053755329023280025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK) = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6753306188322459053755329023280025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1437518541926 : Int) * 6753306188322459053755329023280025000000 ≤ (8829377170533092046974753770095046745201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3959071370453141836106469049934076302976 rfl
  have hInt18 : (8829377170533092046974753770095046745201 : Int) * 1099511627776 < ((1437518541926 : Int)+1) * 6753306188322459053755329023280025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2794234817869317217648859973345948697023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK)) = N3.frac (1437518541926) 1099511627776 := root129_rdn_cert (1437518541926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P08LogDown = N3.frac (718759270963) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1437518541926 : Int) * 549755813888 = (718759270963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK)) = q11EdgeS003G036082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P08LogUp_exact : rup (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK) = q11EdgeS003G036082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogArgument = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8829377170533092046974753770095046745201 : Int) * 1 * (6753306188322459053755329023280025000000 : Int) = (8829377170533092046974753770095046745201 : Int) * 6753306188322459053755329023280025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK) = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6753306188322459053755329023280025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1437518541927 : Int)-1) * 6753306188322459053755329023280025000000 < (8829377170533092046974753770095046745201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3959071370453141836106469049934076302975 rfl
  have hInt18 : (8829377170533092046974753770095046745201 : Int) * 1099511627776 ≤ (1437518541927 : Int) * 6753306188322459053755329023280025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2794234817869317217648859973345948697024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK)) = N3.frac (1437518541927) 1099511627776 := root129_rup_cert (1437518541927 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P08LogUp = N3.frac (1437518541927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1437518541927 : Int) * 1099511627776 = (1437518541927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P08LogArgument / pow2z q11EdgeS003G036082P08LogK)) = q11EdgeS003G036082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P08LogY_exact : logCoordinate q11EdgeS003G036082P08LogDown = q11EdgeS003G036082P08LogY := by
  have hBridge1 : q11EdgeS003G036082P08LogDown = N3.frac (718759270963) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((718759270963 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (169003457075 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P08LogDown - (1 : Rat)) = N3.frac (169003457075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((718759270963 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1268515084851 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P08LogDown + (1 : Rat)) = N3.frac (1268515084851) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169003457075 : Int) * 549755813888 * (1268515084851 : Int) = (169003457075 : Int) * 549755813888 * (1268515084851 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P08LogDown - (1 : Rat)) / (q11EdgeS003G036082P08LogDown + (1 : Rat))) = N3.frac (169003457075) (1268515084851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P08LogDown = ((q11EdgeS003G036082P08LogDown - (1 : Rat)) / (q11EdgeS003G036082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P08LogDown = N3.frac (169003457075) (1268515084851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt23 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169003457075 : Int) * 1268515084851 = (169003457075 : Int) * 1268515084851 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P08LogDown = q11EdgeS003G036082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P08LogH0 : Rat := ((119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636 : Rat) / 118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011)
def q11EdgeS003G036082P08LogH1 : Rat := ((24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937 : Rat) / 73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811)
def q11EdgeS003G036082P08LogH2 : Rat := ((46420978469867552986455332797579452603405573173950364985389210300725240736 : Rat) / 229158782452508468261227972863479778742893902201921845204167289987277813055)
def q11EdgeS003G036082P08LogH3 : Rat := ((4125891066693720539332368022029798419508207682273 : Rat) / 28482311351857311795496223358323827545248202468411)
def q11EdgeS003G036082P08LogH4 : Rat := ((1995277249107738814957204 : Rat) / 17700435725439937026614211)
def q11EdgeS003G036082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P08LogP1 : Rat := ((28562168503301367555625 : Rat) / 1609130520494539729692201)
def q11EdgeS003G036082P08LogP2 : Rat := ((815797469610980682819287773362333387469140625 : Rat) / 2589301031987028345045111214393075231386200224401)
def q11EdgeS003G036082P08LogP3 : Rat := ((23300944791595707011064215949262983276018038644280635290275634765625 : Rat) / 4166523317318335786567781324790541431688980040034942640075768908859596601)
def q11EdgeS003G036082P08LogP4 : Rat := ((665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625 : Rat) / 6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801)
def q11EdgeS003G036082P08LogP5 : Rat := ((19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625 : Rat) / 10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001)
def q11EdgeS003G036082P08LogP6 : Rat := ((542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625 : Rat) / 17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201)
theorem q11EdgeS003G036082P08LogH6_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 6 0 = q11EdgeS003G036082P08LogH6 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P08LogH5_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 5 1 = q11EdgeS003G036082P08LogH5 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28562168503301367555625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1609130520494539729692201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH6)) = q11EdgeS003G036082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 5 0 q11EdgeS003G036082P08LogH6 q11EdgeS003G036082P08LogH5 q11EdgeS003G036082P08LogH6_exact hBridge32
theorem q11EdgeS003G036082P08LogH4_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 4 2 = q11EdgeS003G036082P08LogH4 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH4 = N3.frac (1995277249107738814957204) (17700435725439937026614211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17700435725439937026614211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28562168503301367555625 : Int) * (1 : Int) * (17700435725439937026614211 : Int) = (28562168503301367555625 : Int) * 1609130520494539729692201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH5) = N3.frac (28562168503301367555625) (17700435725439937026614211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17700435725439937026614211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17700435725439937026614211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17700435725439937026614211 + (28562168503301367555625 : Int) * 9) * (17700435725439937026614211 : Int) = (1995277249107738814957204 : Int) * 9 * 17700435725439937026614211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH5)) = N3.frac (1995277249107738814957204) (17700435725439937026614211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17700435725439937026614211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17700435725439937026614211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1995277249107738814957204 : Int) * 17700435725439937026614211 = (1995277249107738814957204 : Int) * 17700435725439937026614211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH5)) = q11EdgeS003G036082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 4 1 q11EdgeS003G036082P08LogH5 q11EdgeS003G036082P08LogH4 q11EdgeS003G036082P08LogH5_exact hBridge32
theorem q11EdgeS003G036082P08LogH3_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 3 3 = q11EdgeS003G036082P08LogH3 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH3 = N3.frac (4125891066693720539332368022029798419508207682273) (28482311351857311795496223358323827545248202468411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P08LogH4 = N3.frac (1995277249107738814957204) (17700435725439937026614211) := rfl
  have hInt19 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17700435725439937026614211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28482311351857311795496223358323827545248202468411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28562168503301367555625 : Int) * (1995277249107738814957204 : Int) * (28482311351857311795496223358323827545248202468411 : Int) = (56989444999818854261478970840680198758464472500 : Int) * 1609130520494539729692201 * 17700435725439937026614211 := rfl
  have hBridge23 : ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH4) = N3.frac (56989444999818854261478970840680198758464472500) (28482311351857311795496223358323827545248202468411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28482311351857311795496223358323827545248202468411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28482311351857311795496223358323827545248202468411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28482311351857311795496223358323827545248202468411 + (56989444999818854261478970840680198758464472500 : Int) * 7) * (28482311351857311795496223358323827545248202468411 : Int) = (4125891066693720539332368022029798419508207682273 : Int) * 7 * 28482311351857311795496223358323827545248202468411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH4)) = N3.frac (4125891066693720539332368022029798419508207682273) (28482311351857311795496223358323827545248202468411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28482311351857311795496223358323827545248202468411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28482311351857311795496223358323827545248202468411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4125891066693720539332368022029798419508207682273 : Int) * 28482311351857311795496223358323827545248202468411 = (4125891066693720539332368022029798419508207682273 : Int) * 28482311351857311795496223358323827545248202468411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH4)) = q11EdgeS003G036082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 3 2 q11EdgeS003G036082P08LogH4 q11EdgeS003G036082P08LogH3 q11EdgeS003G036082P08LogH4_exact hBridge32
theorem q11EdgeS003G036082P08LogH2_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 2 4 = q11EdgeS003G036082P08LogH2 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH2 = N3.frac (46420978469867552986455332797579452603405573173950364985389210300725240736) (229158782452508468261227972863479778742893902201921845204167289987277813055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P08LogH3 = N3.frac (4125891066693720539332368022029798419508207682273) (28482311351857311795496223358323827545248202468411) := rfl
  have hInt19 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28482311351857311795496223358323827545248202468411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45831756490501693652245594572695955748578780440384369040833457997455562611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28562168503301367555625 : Int) * (4125891066693720539332368022029798419508207682273 : Int) * (45831756490501693652245594572695955748578780440384369040833457997455562611 : Int) = (117844395873171866841947644976699370965358546713199188911150460653935625 : Int) * 1609130520494539729692201 * 28482311351857311795496223358323827545248202468411 := rfl
  have hBridge23 : ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH3) = N3.frac (117844395873171866841947644976699370965358546713199188911150460653935625) (45831756490501693652245594572695955748578780440384369040833457997455562611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45831756490501693652245594572695955748578780440384369040833457997455562611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229158782452508468261227972863479778742893902201921845204167289987277813055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45831756490501693652245594572695955748578780440384369040833457997455562611 + (117844395873171866841947644976699370965358546713199188911150460653935625 : Int) * 5) * (229158782452508468261227972863479778742893902201921845204167289987277813055 : Int) = (46420978469867552986455332797579452603405573173950364985389210300725240736 : Int) * 5 * 45831756490501693652245594572695955748578780440384369040833457997455562611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH3)) = N3.frac (46420978469867552986455332797579452603405573173950364985389210300725240736) (229158782452508468261227972863479778742893902201921845204167289987277813055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229158782452508468261227972863479778742893902201921845204167289987277813055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229158782452508468261227972863479778742893902201921845204167289987277813055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46420978469867552986455332797579452603405573173950364985389210300725240736 : Int) * 229158782452508468261227972863479778742893902201921845204167289987277813055 = (46420978469867552986455332797579452603405573173950364985389210300725240736 : Int) * 229158782452508468261227972863479778742893902201921845204167289987277813055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH3)) = q11EdgeS003G036082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 2 3 q11EdgeS003G036082P08LogH3 q11EdgeS003G036082P08LogH2 q11EdgeS003G036082P08LogH3_exact hBridge32
theorem q11EdgeS003G036082P08LogH1_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 1 5 = q11EdgeS003G036082P08LogH1 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH1 = N3.frac (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937) (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P08LogH2 = N3.frac (46420978469867552986455332797579452603405573173950364985389210300725240736) (229158782452508468261227972863479778742893902201921845204167289987277813055) := rfl
  have hInt19 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229158782452508468261227972863479778742893902201921845204167289987277813055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28562168503301367555625 : Int) * (46420978469867552986455332797579452603405573173950364985389210300725240736 : Int) * (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) = (265176761828896386660520565841686985633484885038296147001794650413628192830890075034669599188000 : Int) * 1609130520494539729692201 * 229158782452508468261227972863479778742893902201921845204167289987277813055 := rfl
  have hBridge23 : ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH2) = N3.frac (265176761828896386660520565841686985633484885038296147001794650413628192830890075034669599188000) (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 + (265176761828896386660520565841686985633484885038296147001794650413628192830890075034669599188000 : Int) * 3) * (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) = (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937 : Int) * 3 * 73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH2)) = N3.frac (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937) (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937 : Int) * 73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 = (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937 : Int) * 73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH2)) = q11EdgeS003G036082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 1 4 q11EdgeS003G036082P08LogH2 q11EdgeS003G036082P08LogH1 q11EdgeS003G036082P08LogH2_exact hBridge32
theorem q11EdgeS003G036082P08LogH0_exact : hsum (q11EdgeS003G036082P08LogY ^ 2) 0 6 = q11EdgeS003G036082P08LogH0 := by
  have hBridge1 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt2 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge6 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge8 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P08LogH0 = N3.frac (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636) (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P08LogH1 = N3.frac (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937) (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811) := rfl
  have hInt19 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28562168503301367555625 : Int) * (24848269487408892997877233595766933820570332816743090891604598124329660535417391675862406370486937 : Int) * (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) = (709720460114814700902998057067445191501372823667313205251429626052311587704120430119976376665376416476049387344683370625 : Int) * 1609130520494539729692201 * 73749278176739989833650139089775740504810543795114384233808410421748097027759504802483210313896811 := rfl
  have hBridge23 : ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH1) = N3.frac (709720460114814700902998057067445191501372823667313205251429626052311587704120430119976376665376416476049387344683370625) (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 + (709720460114814700902998057067445191501372823667313205251429626052311587704120430119976376665376416476049387344683370625 : Int) * 1) * (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) = (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636 : Int) * 1 * 118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH1)) = N3.frac (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636) (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636 : Int) * 118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 = (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636 : Int) * 118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P08LogY ^ 2) * q11EdgeS003G036082P08LogH1)) = q11EdgeS003G036082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 0 5 q11EdgeS003G036082P08LogH1 q11EdgeS003G036082P08LogH0 q11EdgeS003G036082P08LogH1_exact hBridge32
theorem q11EdgeS003G036082P08LogP0_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P08LogP0 := by
  have hBridge1 : q11EdgeS003G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P08LogP1_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P08LogP1 := by
  have hBridge1 : q11EdgeS003G036082P08LogP1 = N3.frac (28562168503301367555625) (1609130520494539729692201) := rfl
  have hBridge2 : q11EdgeS003G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt4 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge8 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge10 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28562168503301367555625 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1 * 1609130520494539729692201 := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogP0 * (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28562168503301367555625 : Int) * 1609130520494539729692201 = (28562168503301367555625 : Int) * 1609130520494539729692201 := rfl
  have hBridge19 : (q11EdgeS003G036082P08LogP0 * (q11EdgeS003G036082P08LogY ^ 2)) = q11EdgeS003G036082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 0 q11EdgeS003G036082P08LogP0 q11EdgeS003G036082P08LogP1 q11EdgeS003G036082P08LogP0_exact hBridge19
theorem q11EdgeS003G036082P08LogP2_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P08LogP2 := by
  have hBridge1 : q11EdgeS003G036082P08LogP2 = N3.frac (815797469610980682819287773362333387469140625) (2589301031987028345045111214393075231386200224401) := rfl
  have hBridge2 : q11EdgeS003G036082P08LogP1 = N3.frac (28562168503301367555625) (1609130520494539729692201) := rfl
  have hBridge3 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt4 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge8 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge10 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge9.trans hBridge8
  have hInt11 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2589301031987028345045111214393075231386200224401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28562168503301367555625 : Int) * (28562168503301367555625 : Int) * (2589301031987028345045111214393075231386200224401 : Int) = (815797469610980682819287773362333387469140625 : Int) * 1609130520494539729692201 * 1609130520494539729692201 := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogP1 * (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (815797469610980682819287773362333387469140625) (2589301031987028345045111214393075231386200224401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2589301031987028345045111214393075231386200224401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2589301031987028345045111214393075231386200224401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (815797469610980682819287773362333387469140625 : Int) * 2589301031987028345045111214393075231386200224401 = (815797469610980682819287773362333387469140625 : Int) * 2589301031987028345045111214393075231386200224401 := rfl
  have hBridge19 : (q11EdgeS003G036082P08LogP1 * (q11EdgeS003G036082P08LogY ^ 2)) = q11EdgeS003G036082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 1 q11EdgeS003G036082P08LogP1 q11EdgeS003G036082P08LogP2 q11EdgeS003G036082P08LogP1_exact hBridge19
theorem q11EdgeS003G036082P08LogP3_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P08LogP3 := by
  have hBridge1 : q11EdgeS003G036082P08LogP3 = N3.frac (23300944791595707011064215949262983276018038644280635290275634765625) (4166523317318335786567781324790541431688980040034942640075768908859596601) := rfl
  have hBridge2 : q11EdgeS003G036082P08LogP2 = N3.frac (815797469610980682819287773362333387469140625) (2589301031987028345045111214393075231386200224401) := rfl
  have hBridge3 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt4 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge8 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge10 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge9.trans hBridge8
  have hInt11 : (2589301031987028345045111214393075231386200224401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4166523317318335786567781324790541431688980040034942640075768908859596601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (815797469610980682819287773362333387469140625 : Int) * (28562168503301367555625 : Int) * (4166523317318335786567781324790541431688980040034942640075768908859596601 : Int) = (23300944791595707011064215949262983276018038644280635290275634765625 : Int) * 2589301031987028345045111214393075231386200224401 * 1609130520494539729692201 := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogP2 * (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (23300944791595707011064215949262983276018038644280635290275634765625) (4166523317318335786567781324790541431688980040034942640075768908859596601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4166523317318335786567781324790541431688980040034942640075768908859596601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4166523317318335786567781324790541431688980040034942640075768908859596601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23300944791595707011064215949262983276018038644280635290275634765625 : Int) * 4166523317318335786567781324790541431688980040034942640075768908859596601 = (23300944791595707011064215949262983276018038644280635290275634765625 : Int) * 4166523317318335786567781324790541431688980040034942640075768908859596601 := rfl
  have hBridge19 : (q11EdgeS003G036082P08LogP2 * (q11EdgeS003G036082P08LogY ^ 2)) = q11EdgeS003G036082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 2 q11EdgeS003G036082P08LogP2 q11EdgeS003G036082P08LogP3 q11EdgeS003G036082P08LogP2_exact hBridge19
theorem q11EdgeS003G036082P08LogP4_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P08LogP4 := by
  have hBridge1 : q11EdgeS003G036082P08LogP4 = N3.frac (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625) (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801) := rfl
  have hBridge2 : q11EdgeS003G036082P08LogP3 = N3.frac (23300944791595707011064215949262983276018038644280635290275634765625) (4166523317318335786567781324790541431688980040034942640075768908859596601) := rfl
  have hBridge3 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt4 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge8 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge10 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge9.trans hBridge8
  have hInt11 : (4166523317318335786567781324790541431688980040034942640075768908859596601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23300944791595707011064215949262983276018038644280635290275634765625 : Int) * (28562168503301367555625 : Int) * (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 : Int) = (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625 : Int) * 4166523317318335786567781324790541431688980040034942640075768908859596601 * 1609130520494539729692201 := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogP3 * (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625) (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625 : Int) * 6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 = (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625 : Int) * 6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 := rfl
  have hBridge19 : (q11EdgeS003G036082P08LogP3 * (q11EdgeS003G036082P08LogY ^ 2)) = q11EdgeS003G036082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 3 q11EdgeS003G036082P08LogP3 q11EdgeS003G036082P08LogP4 q11EdgeS003G036082P08LogP3_exact hBridge19
theorem q11EdgeS003G036082P08LogP5_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P08LogP5 := by
  have hBridge1 : q11EdgeS003G036082P08LogP5 = N3.frac (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625) (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001) := rfl
  have hBridge2 : q11EdgeS003G036082P08LogP4 = N3.frac (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625) (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801) := rfl
  have hBridge3 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt4 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge8 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge10 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge9.trans hBridge8
  have hInt11 : (6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (665525511423678950677030894561597524580634702915697993370374641435018642491186676025390625 : Int) * (28562168503301367555625 : Int) * (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 : Int) = (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625 : Int) * 6704479834249089984877285371797794591346413072283125839437128220158917911614500436589382755808801 * 1609130520494539729692201 := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogP4 * (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625) (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625 : Int) * 10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 = (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625 : Int) * 10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 := rfl
  have hBridge19 : (q11EdgeS003G036082P08LogP4 * (q11EdgeS003G036082P08LogY ^ 2)) = q11EdgeS003G036082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 4 q11EdgeS003G036082P08LogP4 q11EdgeS003G036082P08LogP5 q11EdgeS003G036082P08LogP4_exact hBridge19
theorem q11EdgeS003G036082P08LogP6_exact : (q11EdgeS003G036082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P08LogP6 := by
  have hBridge1 : q11EdgeS003G036082P08LogP6 = N3.frac (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625) (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201) := rfl
  have hBridge2 : q11EdgeS003G036082P08LogP5 = N3.frac (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625) (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001) := rfl
  have hBridge3 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hInt4 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge8 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge10 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge9.trans hBridge8
  have hInt11 : (10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19008851800528937409995414481315476549466408547345428224132369361607955452759346943629552026805825138092041015625 : Int) * (28562168503301367555625 : Int) * (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 : Int) = (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625 : Int) * 10788383125330383621848735871874259688273028558783669949052435579166580953473418319134604636052412822749084955308536861001 * 1609130520494539729692201 := rfl
  have hBridge15 : (q11EdgeS003G036082P08LogP5 * (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625) (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625 : Int) * 17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 = (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625 : Int) * 17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 := rfl
  have hBridge19 : (q11EdgeS003G036082P08LogP5 * (q11EdgeS003G036082P08LogY ^ 2)) = q11EdgeS003G036082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08LogY ^ 2) 5 q11EdgeS003G036082P08LogP5 q11EdgeS003G036082P08LogP6 q11EdgeS003G036082P08LogP5_exact hBridge19
def q11EdgeS003G036082P08LogPositive : QI := ⟨((294726605153 : Rat) / 1099511627776), ((147363302587 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082P08LogPositive_exact : logPos q11EdgeS003G036082P08LogArgument q11EdgeS003G036082P08LogK = q11EdgeS003G036082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P08LogArgument q11EdgeS003G036082P08LogK q11EdgeS003G036082P08LogDown q11EdgeS003G036082P08LogUp q11EdgeS003G036082P08LogY q11EdgeS003G036082P08LogH0 q11EdgeS003G036082P08LogP6 q11EdgeS003G036082P08LogPositive
    q11EdgeS003G036082P08LogDown_exact q11EdgeS003G036082P08LogUp_exact q11EdgeS003G036082P08LogY_exact q11EdgeS003G036082P08LogH0_exact q11EdgeS003G036082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P08LogDown = N3.frac (718759270963) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082P08LogUp = N3.frac (1437518541927) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P08LogY = N3.frac (169003457075) (1268515084851) := rfl
  have hBridge7 : q11EdgeS003G036082P08LogH0 = N3.frac (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636) (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011) := rfl
  have hBridge8 : q11EdgeS003G036082P08LogP6 = N3.frac (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625) (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (718759270963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718759270962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1268515084851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268515084850 rfl
  have hInt15 : (0 : Int) * 1268515084851 ≤ (169003457075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169003457075 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G036082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169003457075 : Int) * (119381934838749034541239092647684301762504686970287682644828220996884702075911721940600627373241917466715983895738588841636 : Int) * (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) = (20175959700050969505787993311594861991070807708869326174266448717995617456010510090477633827991760402176827525539847874718503698774700 : Int) * 1268515084851 * 118672214378634219840336094590616856571003314146620369439576791370832390488207601510480650996576541050239934508393905471011 := rfl
  have hBridge21 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0) = N3.frac (20175959700050969505787993311594861991070807708869326174266448717995617456010510090477633827991760402176827525539847874718503698774700) (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20175959700050969505787993311594861991070807708869326174266448717995617456010510090477633827991760402176827525539847874718503698774700 : Int) * (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) = (40351919400101939011575986623189723982141615417738652348532897435991234912021020180955267655983520804353655051079695749437007397549400 : Int) * 1 * 150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) = N3.frac (40351919400101939011575986623189723982141615417738652348532897435991234912021020180955267655983520804353655051079695749437007397549400) (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22021316020195834373223144153079449228239681404280672935476053862050706239414173614466947896692876179398134953199471681278727604194996009466669464945374858051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169003457075 : Int) * (542934028180991106034192710821987922812297348069714275226321883469306619457977554966537281949806103215970355409846482336521148681640625 : Int) * (22021316020195834373223144153079449228239681404280672935476053862050706239414173614466947896692876179398134953199471681278727604194996009466669464945374858051 : Int) = (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * 1268515084851 * 17359916553757389443841730254403610057302408274331819844579534518419271996799821376968584714829146317883699234498376396697707136295469732450753201 := rfl
  have hBridge31 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) = N3.frac (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875) (22021316020195834373223144153079449228239681404280672935476053862050706239414173614466947896692876179398134953199471681278727604194996009466669464945374858051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1268515084851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169003457075 : Int) * (169003457075 : Int) * (1609130520494539729692201 : Int) = (28562168503301367555625 : Int) * 1268515084851 * 1268515084851 := rfl
  have hBridge36 : (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) = N3.frac (28562168503301367555625) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G036082P08LogY ^ 2) = (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogY) := pow_two q11EdgeS003G036082P08LogY
  have hBridge38 : (q11EdgeS003G036082P08LogY ^ 2) = N3.frac (28562168503301367555625) (1609130520494539729692201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1609130520494539729692201 - (28562168503301367555625 : Int) * 1) * (1609130520494539729692201 : Int) = (1580568351991238362136576 : Int) * 1 * 1609130520494539729692201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2)) = N3.frac (1580568351991238362136576) (1609130520494539729692201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22021316020195834373223144153079449228239681404280672935476053862050706239414173614466947896692876179398134953199471681278727604194996009466669464945374858051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1609130520494539729692201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21630436268166783482002257035014761089922464917475096604759725041764073227145651461813276004648651071937509399487846703254312967396286944135759446447988146176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1580568351991238362136576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * 1609130520494539729692201 * (21630436268166783482002257035014761089922464917475096604759725041764073227145651461813276004648651071937509399487846703254312967396286944135759446447988146176 : Int) = (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * 22021316020195834373223144153079449228239681404280672935476053862050706239414173614466947896692876179398134953199471681278727604194996009466669464945374858051 * (1580568351991238362136576 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))) = N3.frac (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875) (21630436268166783482002257035014761089922464917475096604759725041764073227145651461813276004648651071937509399487846703254312967396286944135759446447988146176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21630436268166783482002257035014761089922464917475096604759725041764073227145651461813276004648651071937509399487846703254312967396286944135759446447988146176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * (10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 : Int) = (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * 1 * 21630436268166783482002257035014761089922464917475096604759725041764073227145651461813276004648651071937509399487846703254312967396286944135759446447988146176 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2)))) = N3.frac (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875) (10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G036082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G036082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G036082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G036082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1437518541927 : Int) * 549755813888 - (718759270963 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G036082P08LogUp - q11EdgeS003G036082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1437518541926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (718759270963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1437518541926 : Int) = (1 : Int) * 1099511627776 * (718759270963 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G036082P08LogUp - q11EdgeS003G036082P08LogDown) / q11EdgeS003G036082P08LogDown) = N3.frac (1) (1437518541926) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((40351919400101939011575986623189723982141615417738652348532897435991234912021020180955267655983520804353655051079695749437007397549400 : Int) * 10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 - (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * 150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361) * (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 : Int) = (10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525 : Int) * 150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 * 10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) = N3.frac (10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525) (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G036082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525 : Int) * 1 + (0 : Int) * 39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656) * (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 : Int) = (10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525 : Int) * 39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogK : Rat) * L2.lo)) = N3.frac (10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525) (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((40351919400101939011575986623189723982141615417738652348532897435991234912021020180955267655983520804353655051079695749437007397549400 : Int) * 10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 + (91757727726242970719606461285681723879176508146636290620726426343038113341579669477100636591391228069433265414980484009899997656047344207763671875 : Int) * 150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361) * (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) = (31889483373960535740315372423445592492116609809486086466003549064326526067806356489515905392680474362372444249459716079159799673661909354538150182490653817825 : Int) * 150537494091969249622256128701974303921597165950902346594529720823301774426647830944970558764716008680861195176823977970290791785754361 * 10815218134083391741001128517507380544961232458737548302379862520882036613572825730906638002324325535968754699743923351627156483698143472067879723223994073088 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) = N3.frac (31889483373960535740315372423445592492116609809486086466003549064326526067806356489515905392680474362372444249459716079159799673661909354538150182490653817825) (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1437518541926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((31889483373960535740315372423445592492116609809486086466003549064326526067806356489515905392680474362372444249459716079159799673661909354538150182490653817825 : Int) * 1437518541926 + (1 : Int) * 118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968) * (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) = (31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393 : Int) * 118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 * 1437518541926 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogUp - q11EdgeS003G036082P08LogDown) / q11EdgeS003G036082P08LogDown)) = N3.frac (31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393) (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G036082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393 : Int) * 1 + (0 : Int) * 118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968) * (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Int) = (31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393 : Int) * 118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogUp - q11EdgeS003G036082P08LogDown) / q11EdgeS003G036082P08LogDown)) + ((q11EdgeS003G036082P08LogK : Rat) * L2.hi)) = N3.frac (31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393) (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (294726605153 : Int) * 39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 ≤ (10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32104244576908635750008826127042971812260961160302323336211882105377053423666741724769042456673398933924630957174665246207372924340470745462318080821173420032 rfl
  have hInt114 : (10629827790647288576779342355871416781277203961381401095592516890223514896086505998667050888061420119120612410644061413343409675148036468701702869973284345525 : Int) * 1099511627776 < ((294726605153 : Int)+1) * 39655799824972436383670804564193728664857852348704343775392829243234134249767027679991006008522526965218767232394385622632907106893192730915558985154644934656 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7551555248063800633661978437150756852596891188402020439180947137857080826100285955221963551849128031294136275219720376425534182552721985453240904333471514623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogK : Rat) * L2.lo))) = N3.frac (294726605153) 1099511627776 := root129_rdn_cert (294726605153 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((294726605174 : Int)-1) * 118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 < (31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27510224559098038392453311896850663952323772341695368103062978991750261858811793429067863393945961751289264300275760545078234046679467764942873657397166997503 rfl
  have hInt118 : (31889483374043294602900562969796344546709959769930966386111761585326610819606176177951261755537176484046338830709245798762990959745880351060359516146254183393 : Int) * 1099511627776 ≤ (294726605174 : Int) * 118967399474917309151012413692581185994573557046113031326178487729702402749301083039973018025567580895656301697183156867898721320679578192746676955463934803968 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91457174915819270758559101795730522042249784704417663223115508737952140890489289610905154631621619144367037396907396322820487274000110427803803298066767806464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogUp - q11EdgeS003G036082P08LogDown) / q11EdgeS003G036082P08LogDown)) + ((q11EdgeS003G036082P08LogK : Rat) * L2.hi))) = N3.frac (294726605174) 1099511627776 := root129_rup_cert (294726605174 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G036082P08LogPositive.lo = N3.frac (294726605153) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G036082P08LogPositive.hi = N3.frac (147363302587) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (294726605153 : Int) * 1099511627776 = (294726605153 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogK : Rat) * L2.lo))) = q11EdgeS003G036082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (294726605174 : Int) * 549755813888 = (147363302587 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P08LogY * q11EdgeS003G036082P08LogP6) / ((1 : Rat) - (q11EdgeS003G036082P08LogY ^ 2))))) + ((q11EdgeS003G036082P08LogUp - q11EdgeS003G036082P08LogDown) / q11EdgeS003G036082P08LogDown)) + ((q11EdgeS003G036082P08LogK : Rat) * L2.hi))) = q11EdgeS003G036082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G036082P08LogValue : QI := ⟨((294726605153 : Rat) / 1099511627776), ((147363302587 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082P08LogValue_exact : logI q11EdgeS003G036082P08LogArgument = q11EdgeS003G036082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P08LogArgument q11EdgeS003G036082P08LogK q11EdgeS003G036082P08LogPositive q11EdgeS003G036082P08LogValue q11EdgeS003G036082P08LogK_exact q11EdgeS003G036082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P08LogArgument = N3.frac (8829377170533092046974753770095046745201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (8829377170533092046974753770095046745201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8829377170533092046974753770095046745200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P08LogPositive.lo = N3.frac (294726605153) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082P08LogPositive.hi = N3.frac (147363302587) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G036082P08LogValue.lo = N3.frac (294726605153) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082P08LogValue.hi = N3.frac (147363302587) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (294726605153 : Int) * 1099511627776 = (294726605153 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082P08LogPositive.lo = q11EdgeS003G036082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147363302587 : Int) * 549755813888 = (147363302587 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G036082P08LogPositive.hi = q11EdgeS003G036082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P08AtanMagnitude : Rat := ((12095433788872001057 : Rat) / 5821670918750000000)
def q11EdgeS003G036082P08AtanReduced : Rat := ((5821670918750000000 : Rat) / 12095433788872001057)
def q11EdgeS003G036082P08AtanRatio : Rat := ((-452091951372001057 : Rat) / 30012538496494002114)
def q11EdgeS003G036082P08AtanDown : Rat := ((-16562422983 : Rat) / 1099511627776)
def q11EdgeS003G036082P08AtanUp : Rat := ((-8281211491 : Rat) / 549755813888)
def q11EdgeS003G036082P08AtanIndex : Nat := 2
theorem q11EdgeS003G036082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P08AtanArgument = q11EdgeS003G036082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P08AtanArgument = N3.frac (12095433788872001057) (5821670918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt5 : (0 : Int) * 5821670918750000000 ≤ (12095433788872001057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12095433788872001057 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P08AtanMagnitude = N3.frac (12095433788872001057) (5821670918750000000) := rfl
  have hInt8 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12095433788872001057 : Int) * 5821670918750000000 = (12095433788872001057 : Int) * 5821670918750000000 := rfl
  have hBridge11 : q11EdgeS003G036082P08AtanArgument = q11EdgeS003G036082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P08AtanMagnitude = q11EdgeS003G036082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P08AtanMagnitude = N3.frac (12095433788872001057) (5821670918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt5 : (1 : Int) * 5821670918750000000 < (12095433788872001057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6273762870122001056 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5821670918750000000 * (12095433788872001057 : Int) = (5821670918750000000 : Int) * 1 * (12095433788872001057 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P08AtanMagnitude) = N3.frac (5821670918750000000) (12095433788872001057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P08AtanReduced = N3.frac (5821670918750000000) (12095433788872001057) := rfl
  have hInt14 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5821670918750000000 : Int) * 12095433788872001057 = (5821670918750000000 : Int) * 12095433788872001057 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P08AtanMagnitude) = q11EdgeS003G036082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P08AtanIndex_exact : atIdx q11EdgeS003G036082P08AtanReduced = q11EdgeS003G036082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P08AtanReduced = N3.frac (5821670918750000000) (12095433788872001057) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12095433788872001057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12095433788872001056 rfl
  have hInt12 : (1 : Int) * 12095433788872001057 ≤ (5821670918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34477933561127998943 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (12095433788872001057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12095433788872001056 rfl
  have hInt24 : (3 : Int) * 12095433788872001057 ≤ (5821670918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10287065983383996829 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (12095433788872001057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12095433788872001056 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5821670918750000000 : Int) * 8 < (5 : Int) * 12095433788872001057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13903801594360005284 rfl
  have hBridge37 : q11EdgeS003G036082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G036082P08AtanIndex]
theorem q11EdgeS003G036082P08AtanRatio_exact : (q11EdgeS003G036082P08AtanReduced - (q11EdgeS003G036082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P08AtanReduced * ((q11EdgeS003G036082P08AtanIndex : Rat) / 4)) = q11EdgeS003G036082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P08AtanReduced = N3.frac (5821670918750000000) (12095433788872001057) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G036082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G036082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24190867577744002114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5821670918750000000 : Int) * 2 - (1 : Int) * 12095433788872001057) * (24190867577744002114 : Int) = (-452091951372001057 : Int) * 12095433788872001057 * 2 := rfl
  have hBridge16 : (q11EdgeS003G036082P08AtanReduced - ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-452091951372001057) (24190867577744002114) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5821670918750000000 : Int) * (1 : Int) * (12095433788872001057 : Int) = (2910835459375000000 : Int) * 12095433788872001057 * 2 := rfl
  have hBridge22 : (q11EdgeS003G036082P08AtanReduced * ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2910835459375000000) (12095433788872001057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12095433788872001057 + (2910835459375000000 : Int) * 1) * (12095433788872001057 : Int) = (15006269248247001057 : Int) * 1 * 12095433788872001057 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P08AtanReduced * ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15006269248247001057) (12095433788872001057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24190867577744002114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12095433788872001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30012538496494002114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15006269248247001057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-452091951372001057 : Int) * 12095433788872001057 * (30012538496494002114 : Int) = (-452091951372001057 : Int) * 24190867577744002114 * (15006269248247001057 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P08AtanReduced - ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P08AtanReduced * ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-452091951372001057) (30012538496494002114) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P08AtanRatio = N3.frac (-452091951372001057) (30012538496494002114) := rfl
  have hInt35 : (30012538496494002114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30012538496494002114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-452091951372001057 : Int) * 30012538496494002114 = (-452091951372001057 : Int) * 30012538496494002114 := rfl
  have hBridge38 : ((q11EdgeS003G036082P08AtanReduced - ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P08AtanReduced * ((q11EdgeS003G036082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P08AtanDown_exact : rdn q11EdgeS003G036082P08AtanRatio = q11EdgeS003G036082P08AtanDown := by
  have hBridge1 : q11EdgeS003G036082P08AtanRatio = N3.frac (-452091951372001057) (30012538496494002114) := rfl
  have hInt2 : 0 < (30012538496494002114 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-16562422983 : Int) * 30012538496494002114 ≤ (-452091951372001057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15047406842101626830 rfl
  have hInt4 : (-452091951372001057 : Int) * 1099511627776 < ((-16562422983 : Int)+1) * 30012538496494002114 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14965131654392375283 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P08AtanRatio) = N3.frac (-16562422983) 1099511627776 := root129_rdn_cert (-16562422983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16562422983 : Int) * 1099511627776 = (-16562422983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P08AtanRatio) = q11EdgeS003G036082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P08AtanUp_exact : rup q11EdgeS003G036082P08AtanRatio = q11EdgeS003G036082P08AtanUp := by
  have hBridge1 : q11EdgeS003G036082P08AtanRatio = N3.frac (-452091951372001057) (30012538496494002114) := rfl
  have hInt2 : 0 < (30012538496494002114 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-16562422982 : Int)-1) * 30012538496494002114 < (-452091951372001057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15047406842101626829 rfl
  have hInt4 : (-452091951372001057 : Int) * 1099511627776 ≤ (-16562422982 : Int) * 30012538496494002114 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14965131654392375284 rfl
  have hBridge5 : (rup q11EdgeS003G036082P08AtanRatio) = N3.frac (-16562422982) 1099511627776 := root129_rup_cert (-16562422982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P08AtanUp = N3.frac (-8281211491) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16562422982 : Int) * 549755813888 = (-8281211491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P08AtanRatio) = q11EdgeS003G036082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P08AtanH0 : Rat := ((994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G036082P08AtanH1 : Rat := ((822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G036082P08AtanH2 : Rat := ((136025177820522383884765306385084181441902101175946496031167321507682755757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G036082P08AtanH3 : Rat := ((16073681300392197314588807608002742823049443021991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G036082P08AtanH4 : Rat := ((13295715191065310662203335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P08AtanP1 : Rat := ((274313855067806618289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082P08AtanP2 : Rat := ((75248091082161614719335925673790149287521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082P08AtanP3 : Rat := ((20641593951241192855669818357852743291812552688082261758071569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082P08AtanP4 : Rat := ((5662275211509290328965589322629792777511377035317896879035184260749835943926325441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082P08AtanP5 : Rat := ((1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082P08AtanP6 : Rat := ((426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082P08AtanH6_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 6 0 = q11EdgeS003G036082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P08AtanH5_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 5 1 = q11EdgeS003G036082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-274313855067806618289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH6)) = q11EdgeS003G036082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P08AtanDown ^ 2) 5 0 q11EdgeS003G036082P08AtanH6 q11EdgeS003G036082P08AtanH5 q11EdgeS003G036082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9fb44df7ed3b19bd : q11EdgeS003G036082P08AtanH4 = N3.frac (13295715191065310662203335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanH4_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 4 2 = q11EdgeS003G036082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH4 = N3.frac (13295715191065310662203335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fb44df7ed3b19bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-274313855067806618289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-274313855067806618289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH5) = N3.frac (-274313855067806618289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-274313855067806618289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295715191065310662203335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH5)) = N3.frac (13295715191065310662203335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295715191065310662203335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295715191065310662203335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH5)) = q11EdgeS003G036082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P08AtanDown ^ 2) 4 1 q11EdgeS003G036082P08AtanH5 q11EdgeS003G036082P08AtanH4 q11EdgeS003G036082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_104255b733b305fb : q11EdgeS003G036082P08AtanH3 = N3.frac (16073681300392197314588807608002742823049443021991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanH3_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 3 3 = q11EdgeS003G036082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH3 = N3.frac (16073681300392197314588807608002742823049443021991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_104255b733b305fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P08AtanH4 = N3.frac (13295715191065310662203335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fb44df7ed3b19bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-274313855067806618289 : Int) * (13295715191065310662203335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-405244321104969378817935982338627595116421535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH4) = N3.frac (-405244321104969378817935982338627595116421535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-405244321104969378817935982338627595116421535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073681300392197314588807608002742823049443021991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH4)) = N3.frac (16073681300392197314588807608002742823049443021991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073681300392197314588807608002742823049443021991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073681300392197314588807608002742823049443021991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH4)) = q11EdgeS003G036082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P08AtanDown ^ 2) 3 2 q11EdgeS003G036082P08AtanH4 q11EdgeS003G036082P08AtanH3 q11EdgeS003G036082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eebd4773d11770fe : q11EdgeS003G036082P08AtanH2 = N3.frac (136025177820522383884765306385084181441902101175946496031167321507682755757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanH2_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 2 4 = q11EdgeS003G036082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH2 = N3.frac (136025177820522383884765306385084181441902101175946496031167321507682755757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eebd4773d11770fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P08AtanH3 = N3.frac (16073681300392197314588807608002742823049443021991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_104255b733b305fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-274313855067806618289 : Int) * (16073681300392197314588807608002742823049443021991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4409233482641898629720234424108855362831776695232748839271198369793399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH3) = N3.frac (-4409233482641898629720234424108855362831776695232748839271198369793399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4409233482641898629720234424108855362831776695232748839271198369793399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136025177820522383884765306385084181441902101175946496031167321507682755757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH3)) = N3.frac (136025177820522383884765306385084181441902101175946496031167321507682755757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136025177820522383884765306385084181441902101175946496031167321507682755757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136025177820522383884765306385084181441902101175946496031167321507682755757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH3)) = q11EdgeS003G036082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P08AtanDown ^ 2) 2 3 q11EdgeS003G036082P08AtanH3 q11EdgeS003G036082P08AtanH2 q11EdgeS003G036082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cde25d12e28d076e : q11EdgeS003G036082P08AtanH1 = N3.frac (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanH1_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 1 5 = q11EdgeS003G036082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH1 = N3.frac (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cde25d12e28d076e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P08AtanH2 = N3.frac (136025177820522383884765306385084181441902101175946496031167321507682755757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eebd4773d11770fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-274313855067806618289 : Int) * (136025177820522383884765306385084181441902101175946496031167321507682755757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-37313590914231400547389357199403162403251161440336990004596170197469284865288097835522516239773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH2) = N3.frac (-37313590914231400547389357199403162403251161440336990004596170197469284865288097835522516239773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-37313590914231400547389357199403162403251161440336990004596170197469284865288097835522516239773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH2)) = N3.frac (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH2)) = q11EdgeS003G036082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P08AtanDown ^ 2) 1 4 q11EdgeS003G036082P08AtanH2 q11EdgeS003G036082P08AtanH1 q11EdgeS003G036082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80924544dfeb05ff : q11EdgeS003G036082P08AtanH0 = N3.frac (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanH0_exact : hsum (-q11EdgeS003G036082P08AtanDown ^ 2) 0 6 = q11EdgeS003G036082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge8 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (-274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P08AtanH0 = N3.frac (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80924544dfeb05ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P08AtanH1 = N3.frac (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cde25d12e28d076e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-274313855067806618289 : Int) * (822243068056807687520441188803679354634831487622990305459597230500962186570950747465333835921862441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-75184221933814599204623940545699822175959069734573712994446598209696313575922340594795487514288230214243312655617594483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH1) = N3.frac (-75184221933814599204623940545699822175959069734573712994446598209696313575922340594795487514288230214243312655617594483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-75184221933814599204623940545699822175959069734573712994446598209696313575922340594795487514288230214243312655617594483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH1)) = N3.frac (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P08AtanDown ^ 2)) * q11EdgeS003G036082P08AtanH1)) = q11EdgeS003G036082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P08AtanDown ^ 2) 0 5 q11EdgeS003G036082P08AtanH1 q11EdgeS003G036082P08AtanH0 q11EdgeS003G036082P08AtanH1_exact hBridge33
theorem q11EdgeS003G036082P08AtanP0_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82ab78c6beba9768 : q11EdgeS003G036082P08AtanP1 = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanP1_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP1 = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82ab78c6beba9768
  have hBridge2 : q11EdgeS003G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge10 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (274313855067806618289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08AtanP0 * (q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274313855067806618289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (274313855067806618289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P08AtanP0 * (q11EdgeS003G036082P08AtanDown ^ 2)) = q11EdgeS003G036082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08AtanDown ^ 2) 0 q11EdgeS003G036082P08AtanP0 q11EdgeS003G036082P08AtanP1 q11EdgeS003G036082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfe44c16071dcdaf : q11EdgeS003G036082P08AtanP2 = N3.frac (75248091082161614719335925673790149287521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanP2_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP2 = N3.frac (75248091082161614719335925673790149287521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfe44c16071dcdaf
  have hBridge2 : q11EdgeS003G036082P08AtanP1 = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82ab78c6beba9768
  have hBridge3 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge10 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274313855067806618289 : Int) * (274313855067806618289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (75248091082161614719335925673790149287521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08AtanP1 * (q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (75248091082161614719335925673790149287521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75248091082161614719335925673790149287521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (75248091082161614719335925673790149287521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P08AtanP1 * (q11EdgeS003G036082P08AtanDown ^ 2)) = q11EdgeS003G036082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08AtanDown ^ 2) 1 q11EdgeS003G036082P08AtanP1 q11EdgeS003G036082P08AtanP2 q11EdgeS003G036082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a95e4711556300f3 : q11EdgeS003G036082P08AtanP3 = N3.frac (20641593951241192855669818357852743291812552688082261758071569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanP3_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP3 = N3.frac (20641593951241192855669818357852743291812552688082261758071569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a95e4711556300f3
  have hBridge2 : q11EdgeS003G036082P08AtanP2 = N3.frac (75248091082161614719335925673790149287521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfe44c16071dcdaf
  have hBridge3 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge10 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75248091082161614719335925673790149287521 : Int) * (274313855067806618289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20641593951241192855669818357852743291812552688082261758071569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08AtanP2 * (q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (20641593951241192855669818357852743291812552688082261758071569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20641593951241192855669818357852743291812552688082261758071569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20641593951241192855669818357852743291812552688082261758071569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P08AtanP2 * (q11EdgeS003G036082P08AtanDown ^ 2)) = q11EdgeS003G036082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08AtanDown ^ 2) 2 q11EdgeS003G036082P08AtanP2 q11EdgeS003G036082P08AtanP3 q11EdgeS003G036082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_988a1a47343fd428 : q11EdgeS003G036082P08AtanP4 = N3.frac (5662275211509290328965589322629792777511377035317896879035184260749835943926325441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanP4_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP4 = N3.frac (5662275211509290328965589322629792777511377035317896879035184260749835943926325441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_988a1a47343fd428
  have hBridge2 : q11EdgeS003G036082P08AtanP3 = N3.frac (20641593951241192855669818357852743291812552688082261758071569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a95e4711556300f3
  have hBridge3 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge10 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20641593951241192855669818357852743291812552688082261758071569 : Int) * (274313855067806618289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5662275211509290328965589322629792777511377035317896879035184260749835943926325441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08AtanP3 * (q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (5662275211509290328965589322629792777511377035317896879035184260749835943926325441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5662275211509290328965589322629792777511377035317896879035184260749835943926325441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5662275211509290328965589322629792777511377035317896879035184260749835943926325441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P08AtanP3 * (q11EdgeS003G036082P08AtanDown ^ 2)) = q11EdgeS003G036082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08AtanDown ^ 2) 3 q11EdgeS003G036082P08AtanP3 q11EdgeS003G036082P08AtanP4 q11EdgeS003G036082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72e27bfad58523e2 : q11EdgeS003G036082P08AtanP5 = N3.frac (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanP5_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP5 = N3.frac (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72e27bfad58523e2
  have hBridge2 : q11EdgeS003G036082P08AtanP4 = N3.frac (5662275211509290328965589322629792777511377035317896879035184260749835943926325441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_988a1a47343fd428
  have hBridge3 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge10 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5662275211509290328965589322629792777511377035317896879035184260749835943926325441 : Int) * (274313855067806618289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08AtanP4 * (q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P08AtanP4 * (q11EdgeS003G036082P08AtanDown ^ 2)) = q11EdgeS003G036082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08AtanDown ^ 2) 4 q11EdgeS003G036082P08AtanP4 q11EdgeS003G036082P08AtanP5 q11EdgeS003G036082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d86ea289e9ee0877 : q11EdgeS003G036082P08AtanP6 = N3.frac (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanP6_exact : (q11EdgeS003G036082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P08AtanP6 = N3.frac (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d86ea289e9ee0877
  have hBridge2 : q11EdgeS003G036082P08AtanP5 = N3.frac (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72e27bfad58523e2
  have hBridge3 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16562422983 : Int) * (-16562422983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274313855067806618289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P08AtanDown ^ 2) = (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanDown) := pow_two q11EdgeS003G036082P08AtanDown
  have hBridge10 : (q11EdgeS003G036082P08AtanDown ^ 2) = N3.frac (274313855067806618289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1553240541723993532366846158350866150065795569440406489369171180648615834165438938474469412116276590449 : Int) * (274313855067806618289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P08AtanP5 * (q11EdgeS003G036082P08AtanDown ^ 2)) = N3.frac (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P08AtanP5 * (q11EdgeS003G036082P08AtanDown ^ 2)) = q11EdgeS003G036082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P08AtanDown ^ 2) 5 q11EdgeS003G036082P08AtanP5 q11EdgeS003G036082P08AtanP6 q11EdgeS003G036082P08AtanP5_exact hBridge19
def q11EdgeS003G036082P08AtanSeries : QI := ⟨((-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063 : Rat) / (5005 * 2 ^ 520)), ((-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G036082P08AtanShifted : QI := ⟨((734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857 : Rat) / (477313995361328125 * 2 ^ 520)), ((146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G036082P08AtanPositive : QI := ⟨((367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082P08AtanValue : QI := ⟨((1233884059333 : Rat) / 1099511627776), ((1233884059335 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f1a148ccb1cfd07b : q11EdgeS003G036082P08AtanSeries.lo = N3.frac (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58edbacc31459f83 : q11EdgeS003G036082P08AtanSeries.hi = N3.frac (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanSeries_exact : atser q11EdgeS003G036082P08AtanRatio = q11EdgeS003G036082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P08AtanRatio q11EdgeS003G036082P08AtanDown q11EdgeS003G036082P08AtanUp q11EdgeS003G036082P08AtanH0 q11EdgeS003G036082P08AtanP6 q11EdgeS003G036082P08AtanSeries
    q11EdgeS003G036082P08AtanDown_exact q11EdgeS003G036082P08AtanUp_exact q11EdgeS003G036082P08AtanH0_exact q11EdgeS003G036082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P08AtanDown = N3.frac (-16562422983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P08AtanUp = N3.frac (-8281211491) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082P08AtanH0 = N3.frac (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80924544dfeb05ff
  have hBridge7 : q11EdgeS003G036082P08AtanP6 = N3.frac (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d86ea289e9ee0877
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16562422983 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16562422982 rfl
  have hBridge11 : q11EdgeS003G036082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-16562422983 : Int) * (994091018841525992418324257280613871794760771169516478726809405669939638162907937591818665525338776872608477896852167355277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-16464555937654776131621137429130844270562161255404803516262138678728378775332050323683867138665260726935999517479471839958402111131291 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanH0) = N3.frac (-16464555937654776131621137429130844270562161255404803516262138678728378775332050323683867138665260726935999517479471839958402111131291) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082P08AtanDown) = N3.frac (16562422983) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16562422983) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16562422983 : Int) * (426075400847917000382295251331070040391640117065160489278026900876277136534502420283496766494475243171495969347521726121761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) = N3.frac (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) / (13 : Rat)) = N3.frac (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-16464555937654776131621137429130844270562161255404803516262138678728378775332050323683867138665260726935999517479471839958402111131291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanH0) - (((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) / (13 : Rat))) = N3.frac (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-16464555937654776131621137429130844270562161255404803516262138678728378775332050323683867138665260726935999517479471839958402111131291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7056841011494478214808146656937475778965238595944824596201917819965515285616471858172512220994281110028098653213257350810885842833063 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-258757548159762724826597365313029543600149152945039280580177722752373315795409858598457954177564907500647470993947193443459881302389130818776514916431008462553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanH0) + (((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) / (13 : Rat))) = N3.frac (-258757548159762724826597365313029543600149152945039280580177722752373315795409858598457954177564907500647470993947193443459881302389130818776514916431008462553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8281211491 : Int) * 1099511627776 - (-16562422983 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G036082P08AtanUp - q11EdgeS003G036082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-258757548159762724826597365313029543600149152945039280580177722752373315795409858598457954177564907500647470993947193443459881302389130818776514916431008462553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanH0) + (((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P08AtanUp - q11EdgeS003G036082P08AtanDown)) = N3.frac (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082P08AtanSeries.lo = N3.frac (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1a148ccb1cfd07b
  have hBridge53 : q11EdgeS003G036082P08AtanSeries.hi = N3.frac (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58edbacc31459f83
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanH0) - (((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) / (13 : Rat))) = q11EdgeS003G036082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082P08AtanDown * q11EdgeS003G036082P08AtanH0) + (((-q11EdgeS003G036082P08AtanDown) * q11EdgeS003G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P08AtanUp - q11EdgeS003G036082P08AtanDown)) = q11EdgeS003G036082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3ad33a825015aaf0 : q11EdgeS003G036082P08AtanShifted.lo = N3.frac (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9da54c6201d2c7d3 : q11EdgeS003G036082P08AtanShifted.hi = N3.frac (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanShifted_exact : atanS q11EdgeS003G036082P08AtanReduced = q11EdgeS003G036082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P08AtanReduced q11EdgeS003G036082P08AtanRatio q11EdgeS003G036082P08AtanIndex q11EdgeS003G036082P08AtanSeries q11EdgeS003G036082P08AtanShifted
    q11EdgeS003G036082P08AtanIndex_exact q11EdgeS003G036082P08AtanRatio_exact q11EdgeS003G036082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P08AtanSeries.lo = N3.frac (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1a148ccb1cfd07b
  have hBridge9 : q11EdgeS003G036082P08AtanSeries.hi = N3.frac (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58edbacc31459f83
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-258757548159762724826602799080608394348374555217965122436527525986092193310348934075179327624334832183978263828357359039914602938352105026936639298529989921063 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G036082P08AtanSeries.lo) = N3.frac (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-258757548144138373332265824194964649465034355584767546876139542142323235212484873045665027248862775454814693678292259653197241154797413700501677048473026131673 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G036082P08AtanSeries.hi) = N3.frac (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P08AtanShifted.lo = N3.frac (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad33a825015aaf0
  have hBridge21 : q11EdgeS003G036082P08AtanShifted.hi = N3.frac (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9da54c6201d2c7d3
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G036082P08AtanSeries.lo) = q11EdgeS003G036082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G036082P08AtanSeries.hi) = q11EdgeS003G036082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4024d7e0e5cca313 : q11EdgeS003G036082P08AtanPositive.lo = N3.frac (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67a888905df8d215 : q11EdgeS003G036082P08AtanPositive.hi = N3.frac (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P08AtanPositive_exact : atanP q11EdgeS003G036082P08AtanMagnitude = q11EdgeS003G036082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P08AtanMagnitude q11EdgeS003G036082P08AtanReduced q11EdgeS003G036082P08AtanShifted q11EdgeS003G036082P08AtanPositive
    q11EdgeS003G036082P08AtanReduced_exact q11EdgeS003G036082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P08AtanMagnitude = N3.frac (12095433788872001057) (5821670918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt7 : (1 : Int) * 5821670918750000000 < (12095433788872001057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6273762870122001056 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P08AtanShifted.lo = N3.frac (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad33a825015aaf0
  have hBridge24 : q11EdgeS003G036082P08AtanShifted.hi = N3.frac (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9da54c6201d2c7d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (146986334283715447572894995342619576514038079442445501056272223576427957385250400485433694577757622940658064016724533978494890253682713859517631184321498567218055851085514059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P08AtanShifted.hi) = N3.frac (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (734931671417087183589771366194630876297389722165030281419036904312271929957861184228380199822083870947987864596293149723164067871996726629658233815338967265170196542701118857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P08AtanShifted.lo) = N3.frac (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P08AtanPositive.lo = N3.frac (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4024d7e0e5cca313
  have hBridge46 : q11EdgeS003G036082P08AtanPositive.hi = N3.frac (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67a888905df8d215
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P08AtanShifted.hi) = q11EdgeS003G036082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P08AtanShifted.lo) = q11EdgeS003G036082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P08AtanValue_exact : atanI q11EdgeS003G036082P08AtanArgument = q11EdgeS003G036082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P08AtanArgument q11EdgeS003G036082P08AtanMagnitude q11EdgeS003G036082P08AtanPositive q11EdgeS003G036082P08AtanValue
    q11EdgeS003G036082P08AtanMagnitude_exact q11EdgeS003G036082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P08AtanArgument = N3.frac (12095433788872001057) (5821670918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt7 : (0 : Int) * 5821670918750000000 ≤ (12095433788872001057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12095433788872001057 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P08AtanPositive.lo = N3.frac (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4024d7e0e5cca313
  have hBridge10 : q11EdgeS003G036082P08AtanPositive.hi = N3.frac (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67a888905df8d215
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1233884059333 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308881880214584297280045095261890978029519478170855940029369558425439600270543577172502440738403986358161568773529252363225589645842118956267443575634287323786796942925758464 rfl
  have hInt13 : (367710843015406706426504307498833722528838205311597311341234050349630201596631858461424215371128762647934754338783312563954647867644666038418008192981055747081609031851063989 : Int) * 1099511627776 < ((1233884059333 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18784519635819503908275193390551697107366390638054845397907907520983392749564345771312895503419019772642188307639510744797057734401008888370742036062250276213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P08AtanPositive.lo) = N3.frac (1233884059333) 1099511627776 := root129_rdn_cert (1233884059333 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1233884059335 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1544409411881681758238076566590612542385948963639225184715372882398928789703255577999716717821310218800242619131426876937249711002777191561438881634903669489444454360204443647 rfl
  have hInt17 : (1838554215078523586415416808008895713946699708821494847446916612038241634587232047154569924747850755068571610587291658142353716661669391937720529255679882502444082512274184823 : Int) * 1099511627776 ≤ (1233884059335 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93922587370337247703524876671600833298480380405328742421014447333186175397284036719359963387804811853776166274416938602863525898438447661752046423579018510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G036082P08AtanPositive.hi) = N3.frac (1233884059335) 1099511627776 := root129_rup_cert (1233884059335 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P08AtanValue.lo = N3.frac (1233884059333) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082P08AtanValue.hi = N3.frac (1233884059335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1233884059333 : Int) * 1099511627776 = (1233884059333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P08AtanPositive.lo) = q11EdgeS003G036082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1233884059335 : Int) * 1099511627776 = (1233884059335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P08AtanPositive.hi) = q11EdgeS003G036082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P08 : EV := ⟨⟨((-369119171351 : Rat) / 1099511627776), ((-184559585669 : Rat) / 549755813888)⟩, ⟨((294726605153 : Rat) / 2199023255552), ((147363302587 : Rat) / 1099511627776)⟩, ⟨((1233884059333 : Rat) / 1099511627776), ((1233884059335 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082P08AtU_exact : edge q11EdgeS003G036082P08U q11EdgeS003G036082Y = q11EdgeS003G036082P08 := by
  refine q11Edge082_exact q11EdgeS003G036082P08U q11EdgeS003G036082Y q11EdgeS003G036082P08LogArgument q11EdgeS003G036082P08AtanArgument q11EdgeS003G036082P08LogValue q11EdgeS003G036082P08AtanValue q11EdgeS003G036082P08
    q11EdgeS003G036082P08LogArgument_exact q11EdgeS003G036082P08AtanArgument_exact q11EdgeS003G036082P08LogValue_exact q11EdgeS003G036082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P08U = N3.frac (84668036522104007399) (82178501983928005000) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (82178501983928005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82178501983928004999 rfl
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (84668036522104007399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84668036522104007399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P08LogValue.lo = N3.frac (294726605153) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082P08LogValue.hi = N3.frac (147363302587) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (294726605153 : Int) * (2199023255552 : Int) = (294726605153 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) = N3.frac (294726605153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (147363302587 : Int) * (1099511627776 : Int) = (147363302587 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) = N3.frac (147363302587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P08AtanValue.lo = N3.frac (1233884059333) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082P08AtanValue.hi = N3.frac (1233884059335) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((294726605153 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1904296650399 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1904296650399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (84668036522104007399 : Int) * (-1904296650399 : Int) * (180712436969083852335884533760000 : Int) = (-161233058344902858813810412302201 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) - (1 : Rat))) = N3.frac (-161233058344902858813810412302201) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1233884059333 : Int) * (1129452731056774077099278336 : Int) = (628535857716210991941953125 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.lo) = N3.frac (628535857716210991941953125) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-161233058344902858813810412302201 : Int) * 1129452731056774077099278336 + (628535857716210991941953125 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (-60667321110309100103097912302201 : Int) * 180712436969083852335884533760000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.lo)) = N3.frac (-60667321110309100103097912302201) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((147363302587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-952148325189 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) - (1 : Rat)) = N3.frac (-952148325189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (84668036522104007399 : Int) * (-952148325189 : Int) * (90356218484541926167942266880000 : Int) = (-80616529171562415023423114073411 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) - (1 : Rat))) = N3.frac (-80616529171562415023423114073411) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1233884059335 : Int) * (1129452731056774077099278336 : Int) = (628535857717229784352734375 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.hi) = N3.frac (628535857717229784352734375) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-80616529171562415023423114073411 : Int) * 1129452731056774077099278336 + (628535857717229784352734375 : Int) * 90356218484541926167942266880000) * (90356218484541926167942266880000 : Int) = (-30333660554184032275204364073411 : Int) * 90356218484541926167942266880000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.hi)) = N3.frac (-30333660554184032275204364073411) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-369119171351 : Int) * 180712436969083852335884533760000 ≤ (-60667321110309100103097912302201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42803270993629847407867172225024 rfl
  have hInt80 : (-60667321110309100103097912302201 : Int) * 1099511627776 < ((-369119171351 : Int)+1) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137909165975454004928017361534975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.lo))) = N3.frac (-369119171351) 1099511627776 := root129_rdn_cert (-369119171351 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90356218484541926167942266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-369119171338 : Int)-1) * 90356218484541926167942266880000 < (-30333660554184032275204364073411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4222593736498152123722381656063 rfl
  have hInt84 : (-30333660554184032275204364073411 : Int) * 1099511627776 ≤ (-369119171338 : Int) * 90356218484541926167942266880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86133624748043774044219885223936 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.hi))) = N3.frac (-369119171338) 1099511627776 := root129_rup_cert (-369119171338 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P08.g.lo = N3.frac (-369119171351) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-369119171351 : Int) * 1099511627776 = (-369119171351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.lo))) = q11EdgeS003G036082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P08.g.hi = N3.frac (-184559585669) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-369119171338 : Int) * 549755813888 = (-184559585669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P08AtanValue.hi))) = q11EdgeS003G036082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P08.l.lo = N3.frac (294726605153) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (294726605153 : Int) * 2199023255552 = (294726605153 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.lo) = q11EdgeS003G036082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P08.l.hi = N3.frac (147363302587) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (147363302587 : Int) * 1099511627776 = (147363302587 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P08LogValue.hi) = q11EdgeS003G036082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P08.a.lo = N3.frac (1233884059333) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1233884059333 : Int) * 1099511627776 = (1233884059333 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082P08AtanValue.lo = q11EdgeS003G036082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P08.a.hi = N3.frac (1233884059335) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1233884059335 : Int) * 1099511627776 = (1233884059335 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082P08AtanValue.hi = q11EdgeS003G036082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P08_exact : edge (q11EdgeS003G036082X - pinnedEdge 8) q11EdgeS003G036082Y = q11EdgeS003G036082P08 := by
  rw [q11EdgeS003G036082P08U_exact]
  exact q11EdgeS003G036082P08AtU_exact

end Li2Lean.P0.Q11Data
end
