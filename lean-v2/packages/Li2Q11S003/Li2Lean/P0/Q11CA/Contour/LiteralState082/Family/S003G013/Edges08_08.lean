/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082P08U : Rat := ((1422127423010566989239 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082P08LogArgument : Rat := ((2131866607062890583476392263455577141799121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082P08AtanArgument : Rat := ((1422127423010566989239 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082P08U_exact : q11EdgeS003G013082X - pinnedEdge 8 = q11EdgeS003G013082P08U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (40 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (1422127423010566989239 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 8) = N3.frac (1422127423010566989239) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P08U = N3.frac (1422127423010566989239) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1422127423010566989239 : Int) * 1266692313233418805000 = (1422127423010566989239 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 8) = q11EdgeS003G013082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P08LogArgument_exact : q11EdgeS003G013082P08U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P08LogArgument := by
  have hBridge1 : q11EdgeS003G013082P08U = N3.frac (1422127423010566989239) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1422127423010566989239 : Int) * (1422127423010566989239 : Int) * (1604509416404629581060776268527628025000000 : Int) = (2022446407278676139350767263455577141799121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082P08U * q11EdgeS003G013082P08U) = N3.frac (2022446407278676139350767263455577141799121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08U ^ 2) = (q11EdgeS003G013082P08U * q11EdgeS003G013082P08U) := pow_two q11EdgeS003G013082P08U
  have hBridge8 : (q11EdgeS003G013082P08U ^ 2) = N3.frac (2022446407278676139350767263455577141799121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2022446407278676139350767263455577141799121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (2131866607062890583476392263455577141799121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P08U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P08LogArgument = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2131866607062890583476392263455577141799121 : Int) * 1604509416404629581060776268527628025000000 = (2131866607062890583476392263455577141799121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P08U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P08AtanArgument_exact : q11EdgeS003G013082P08U / q11EdgeS003G013082Y = q11EdgeS003G013082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P08U = N3.frac (1422127423010566989239) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1422127423010566989239 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (1422127423010566989239 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P08U / q11EdgeS003G013082Y) = N3.frac (1422127423010566989239) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P08AtanArgument = N3.frac (1422127423010566989239) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422127423010566989239 : Int) * 330787242475000000000 = (1422127423010566989239 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P08U / q11EdgeS003G013082Y) = q11EdgeS003G013082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P08LogK : Int := 0
def q11EdgeS003G013082P08LogDown : Rat := ((1460890225615 : Rat) / 1099511627776)
def q11EdgeS003G013082P08LogUp : Rat := ((91305639101 : Rat) / 68719476736)
def q11EdgeS003G013082P08LogY : Rat := ((361378597839 : Rat) / 2560401853391)
theorem q11EdgeS003G013082P08LogK_exact : logRed q11EdgeS003G013082P08LogArgument = q11EdgeS003G013082P08LogK := by
  have hBridge1 : q11EdgeS003G013082P08LogArgument = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (135203187153228908642554695917416703607281 : Int) * 2131866607062890583476392263455577141799121 + (-179640678274308847993973506116850244783799 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P08LogArgument.num = (2131866607062890583476392263455577141799121 : Int) ∧ q11EdgeS003G013082P08LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (135203187153228908642554695917416703607281) (-179640678274308847993973506116850244783799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2131866607062890583476392263455577141799121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2131866607062890583476392263455577141799121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2131866607062890583476392263455577141799121 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2131866607062890583476392263455577141799121 : Int) * 1 * (1604509416404629581060776268527628025000000 : Int) = (2131866607062890583476392263455577141799121 : Int) * 1604509416404629581060776268527628025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P08LogArgument / pow2z (0 : Int)) = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2131866607062890583476392263455577141799121 : Int) * 3 ≤ (4 : Int) * 1604509416404629581060776268527628025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22437844429846573813928283743780674602637 rfl
  have hBridge42 : (q11EdgeS003G013082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt45 : (2 : Int) * 1604509416404629581060776268527628025000000 ≤ (2131866607062890583476392263455577141799121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3186580988379412588307624253311475375397363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2131866607062890583476392263455577141799121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G013082P08LogDown_exact : rdn (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK) = q11EdgeS003G013082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogArgument = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2131866607062890583476392263455577141799121 : Int) * 1 * (1604509416404629581060776268527628025000000 : Int) = (2131866607062890583476392263455577141799121 : Int) * 1604509416404629581060776268527628025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK) = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604509416404629581060776268527628025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1460890225615 : Int) * 1604509416404629581060776268527628025000000 ≤ (2131866607062890583476392263455577141799121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265713035530092503570332542042239540984896 rfl
  have hInt18 : (2131866607062890583476392263455577141799121 : Int) * 1099511627776 < ((1460890225615 : Int)+1) * 1604509416404629581060776268527628025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1338796380874537077490443726485388484015103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK)) = N3.frac (1460890225615) 1099511627776 := root129_rdn_cert (1460890225615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P08LogDown = N3.frac (1460890225615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1460890225615 : Int) * 1099511627776 = (1460890225615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK)) = q11EdgeS003G013082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P08LogUp_exact : rup (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK) = q11EdgeS003G013082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogArgument = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2131866607062890583476392263455577141799121 : Int) * 1 * (1604509416404629581060776268527628025000000 : Int) = (2131866607062890583476392263455577141799121 : Int) * 1604509416404629581060776268527628025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK) = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604509416404629581060776268527628025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1460890225616 : Int)-1) * 1604509416404629581060776268527628025000000 < (2131866607062890583476392263455577141799121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265713035530092503570332542042239540984895 rfl
  have hInt18 : (2131866607062890583476392263455577141799121 : Int) * 1099511627776 ≤ (1460890225616 : Int) * 1604509416404629581060776268527628025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1338796380874537077490443726485388484015104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK)) = N3.frac (1460890225616) 1099511627776 := root129_rup_cert (1460890225616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P08LogUp = N3.frac (91305639101) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1460890225616 : Int) * 68719476736 = (91305639101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P08LogArgument / pow2z q11EdgeS003G013082P08LogK)) = q11EdgeS003G013082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P08LogY_exact : logCoordinate q11EdgeS003G013082P08LogDown = q11EdgeS003G013082P08LogY := by
  have hBridge1 : q11EdgeS003G013082P08LogDown = N3.frac (1460890225615) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1460890225615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (361378597839 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P08LogDown - (1 : Rat)) = N3.frac (361378597839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1460890225615 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2560401853391 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P08LogDown + (1 : Rat)) = N3.frac (2560401853391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361378597839 : Int) * 1099511627776 * (2560401853391 : Int) = (361378597839 : Int) * 1099511627776 * (2560401853391 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P08LogDown - (1 : Rat)) / (q11EdgeS003G013082P08LogDown + (1 : Rat))) = N3.frac (361378597839) (2560401853391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P08LogDown = ((q11EdgeS003G013082P08LogDown - (1 : Rat)) / (q11EdgeS003G013082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P08LogDown = N3.frac (361378597839) (2560401853391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt23 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361378597839 : Int) * 2560401853391 = (361378597839 : Int) * 2560401853391 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P08LogDown = q11EdgeS003G013082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P08LogH0 : Rat := ((670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396 : Rat) / 665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055)
def q11EdgeS003G013082P08LogH1 : Rat := ((102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063 : Rat) / 304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965)
def q11EdgeS003G013082P08LogH2 : Rat := ((3143934764784413164158221468194950172085056161039865420595109267687460320416 : Rat) / 15495710244010221247533810403116218683927937136766493586948424812132018751255)
def q11EdgeS003G013082P08LogH3 : Rat := ((480187195544119422974066990300675144254770155797111 : Rat) / 3309201837104456184072753725252278974515747923216397)
def q11EdgeS003G013082P08LogH4 : Rat := ((73287584578113481699416980 : Rat) / 649010107433958717961689219)
def q11EdgeS003G013082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P08LogP1 : Rat := ((130594490976081695469921 : Rat) / 6555657650848067858198881)
def q11EdgeS003G013082P08LogP2 : Rat := ((17054921073301883389194762902015597613015746241 : Rat) / 42976647235122807585360437990289337331373349652161)
def q11EdgeS003G013082P08LogP3 : Rat := ((2227278736205108354585548722764310144973304354541247388511130984316961 : Rat) / 281740186254731295409705643693022157889598857032118065217244087493309431841)
def q11EdgeS003G013082P08LogP4 : Rat := ((290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081 : Rat) / 1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921)
def q11EdgeS003G013082P08LogP5 : Rat := ((37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601 : Rat) / 12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401)
def q11EdgeS003G013082P08LogP6 : Rat := ((4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521 : Rat) / 79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281)
theorem q11EdgeS003G013082P08LogH6_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 6 0 = q11EdgeS003G013082P08LogH6 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P08LogH5_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 5 1 = q11EdgeS003G013082P08LogH5 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130594490976081695469921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6555657650848067858198881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH6)) = q11EdgeS003G013082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 5 0 q11EdgeS003G013082P08LogH6 q11EdgeS003G013082P08LogH5 q11EdgeS003G013082P08LogH6_exact hBridge32
theorem q11EdgeS003G013082P08LogH4_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 4 2 = q11EdgeS003G013082P08LogH4 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH4 = N3.frac (73287584578113481699416980) (649010107433958717961689219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72112234159328746440187691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130594490976081695469921 : Int) * (1 : Int) * (72112234159328746440187691 : Int) = (130594490976081695469921 : Int) * 6555657650848067858198881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH5) = N3.frac (130594490976081695469921) (72112234159328746440187691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72112234159328746440187691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649010107433958717961689219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72112234159328746440187691 + (130594490976081695469921 : Int) * 9) * (649010107433958717961689219 : Int) = (73287584578113481699416980 : Int) * 9 * 72112234159328746440187691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH5)) = N3.frac (73287584578113481699416980) (649010107433958717961689219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649010107433958717961689219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649010107433958717961689219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73287584578113481699416980 : Int) * 649010107433958717961689219 = (73287584578113481699416980 : Int) * 649010107433958717961689219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH5)) = q11EdgeS003G013082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 4 1 q11EdgeS003G013082P08LogH5 q11EdgeS003G013082P08LogH4 q11EdgeS003G013082P08LogH5_exact hBridge32
theorem q11EdgeS003G013082P08LogH3_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 3 3 = q11EdgeS003G013082P08LogH3 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH3 = N3.frac (480187195544119422974066990300675144254770155797111) (3309201837104456184072753725252278974515747923216397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P08LogH4 = N3.frac (73287584578113481699416980) (649010107433958717961689219) := rfl
  have hInt19 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649010107433958717961689219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (472743119586350883438964817893182710645106846173771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130594490976081695469921 : Int) * (73287584578113481699416980 : Int) * (472743119586350883438964817893182710645106846173771 : Int) = (1063439422538362790728881772498919087094758517620 : Int) * 6555657650848067858198881 * 649010107433958717961689219 := rfl
  have hBridge23 : ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH4) = N3.frac (1063439422538362790728881772498919087094758517620) (472743119586350883438964817893182710645106846173771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472743119586350883438964817893182710645106846173771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3309201837104456184072753725252278974515747923216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 472743119586350883438964817893182710645106846173771 + (1063439422538362790728881772498919087094758517620 : Int) * 7) * (3309201837104456184072753725252278974515747923216397 : Int) = (480187195544119422974066990300675144254770155797111 : Int) * 7 * 472743119586350883438964817893182710645106846173771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH4)) = N3.frac (480187195544119422974066990300675144254770155797111) (3309201837104456184072753725252278974515747923216397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3309201837104456184072753725252278974515747923216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3309201837104456184072753725252278974515747923216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (480187195544119422974066990300675144254770155797111 : Int) * 3309201837104456184072753725252278974515747923216397 = (480187195544119422974066990300675144254770155797111 : Int) * 3309201837104456184072753725252278974515747923216397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH4)) = q11EdgeS003G013082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 3 2 q11EdgeS003G013082P08LogH4 q11EdgeS003G013082P08LogH3 q11EdgeS003G013082P08LogH4_exact hBridge32
theorem q11EdgeS003G013082P08LogH2_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 2 4 = q11EdgeS003G013082P08LogH2 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH2 = N3.frac (3143934764784413164158221468194950172085056161039865420595109267687460320416) (15495710244010221247533810403116218683927937136766493586948424812132018751255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P08LogH3 = N3.frac (480187195544119422974066990300675144254770155797111) (3309201837104456184072753725252278974515747923216397) := rfl
  have hInt19 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3309201837104456184072753725252278974515747923216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3099142048802044249506762080623243736785587427353298717389684962426403750251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130594490976081695469921 : Int) * (480187195544119422974066990300675144254770155797111 : Int) * (3099142048802044249506762080623243736785587427353298717389684962426403750251 : Int) = (8958543196473782930291877514341287059893746737313340641084861052211314033 : Int) * 6555657650848067858198881 * 3309201837104456184072753725252278974515747923216397 := rfl
  have hBridge23 : ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH3) = N3.frac (8958543196473782930291877514341287059893746737313340641084861052211314033) (3099142048802044249506762080623243736785587427353298717389684962426403750251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3099142048802044249506762080623243736785587427353298717389684962426403750251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15495710244010221247533810403116218683927937136766493586948424812132018751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3099142048802044249506762080623243736785587427353298717389684962426403750251 + (8958543196473782930291877514341287059893746737313340641084861052211314033 : Int) * 5) * (15495710244010221247533810403116218683927937136766493586948424812132018751255 : Int) = (3143934764784413164158221468194950172085056161039865420595109267687460320416 : Int) * 5 * 3099142048802044249506762080623243736785587427353298717389684962426403750251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH3)) = N3.frac (3143934764784413164158221468194950172085056161039865420595109267687460320416) (15495710244010221247533810403116218683927937136766493586948424812132018751255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15495710244010221247533810403116218683927937136766493586948424812132018751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15495710244010221247533810403116218683927937136766493586948424812132018751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3143934764784413164158221468194950172085056161039865420595109267687460320416 : Int) * 15495710244010221247533810403116218683927937136766493586948424812132018751255 = (3143934764784413164158221468194950172085056161039865420595109267687460320416 : Int) * 15495710244010221247533810403116218683927937136766493586948424812132018751255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH3)) = q11EdgeS003G013082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 2 3 q11EdgeS003G013082P08LogH3 q11EdgeS003G013082P08LogH2 q11EdgeS003G013082P08LogH3_exact hBridge32
theorem q11EdgeS003G013082P08LogH1_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 1 5 = q11EdgeS003G013082P08LogH1 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH1 = N3.frac (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063) (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P08LogH2 = N3.frac (3143934764784413164158221468194950172085056161039865420595109267687460320416) (15495710244010221247533810403116218683927937136766493586948424812132018751255) := rfl
  have hInt19 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15495710244010221247533810403116218683927937136766493586948424812132018751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101584571416470387397495775815379506037444772990482861308968866603254425934573031081404290683058345655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130594490976081695469921 : Int) * (3143934764784413164158221468194950172085056161039865420595109267687460320416 : Int) * (101584571416470387397495775815379506037444772990482861308968866603254425934573031081404290683058345655 : Int) = (410580560269027572780126491400097015674371290937321575925620269866294120966023449817851426350207136 : Int) * 6555657650848067858198881 * 15495710244010221247533810403116218683927937136766493586948424812132018751255 := rfl
  have hBridge23 : ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH2) = N3.frac (410580560269027572780126491400097015674371290937321575925620269866294120966023449817851426350207136) (101584571416470387397495775815379506037444772990482861308968866603254425934573031081404290683058345655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101584571416470387397495775815379506037444772990482861308968866603254425934573031081404290683058345655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101584571416470387397495775815379506037444772990482861308968866603254425934573031081404290683058345655 + (410580560269027572780126491400097015674371290937321575925620269866294120966023449817851426350207136 : Int) * 3) * (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 : Int) = (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063 : Int) * 3 * 101584571416470387397495775815379506037444772990482861308968866603254425934573031081404290683058345655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH2)) = N3.frac (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063) (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063 : Int) * 304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 = (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063 : Int) * 304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH2)) = q11EdgeS003G013082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 1 4 q11EdgeS003G013082P08LogH2 q11EdgeS003G013082P08LogH1 q11EdgeS003G013082P08LogH2_exact hBridge32
theorem q11EdgeS003G013082P08LogH0_exact : hsum (q11EdgeS003G013082P08LogY ^ 2) 0 6 = q11EdgeS003G013082P08LogH0 := by
  have hBridge1 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt2 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge6 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge8 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P08LogH0 = N3.frac (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396) (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P08LogH1 = N3.frac (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063) (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965) := rfl
  have hInt19 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130594490976081695469921 : Int) * (102816313097277470115836155289579797084467886863294826036745727412853308297471101430857844962108967063 : Int) * (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) = (4475748024325464269408233735522134248729892237362596178076936825507955695026805900676582303976752649390654525997139898737341 : Int) * 6555657650848067858198881 * 304753714249411162192487327446138518112334318971448583926906599809763277803719093244212872049175036965 := rfl
  have hBridge23 : ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH1) = N3.frac (4475748024325464269408233735522134248729892237362596178076936825507955695026805900676582303976752649390654525997139898737341) (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 + (4475748024325464269408233735522134248729892237362596178076936825507955695026805900676582303976752649390654525997139898737341 : Int) * 1) * (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) = (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396 : Int) * 1 * 665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH1)) = N3.frac (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396) (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396 : Int) * 665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 = (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396 : Int) * 665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P08LogY ^ 2) * q11EdgeS003G013082P08LogH1)) = q11EdgeS003G013082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 0 5 q11EdgeS003G013082P08LogH1 q11EdgeS003G013082P08LogH0 q11EdgeS003G013082P08LogH1_exact hBridge32
theorem q11EdgeS003G013082P08LogP0_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P08LogP0 := by
  have hBridge1 : q11EdgeS003G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P08LogP1_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P08LogP1 := by
  have hBridge1 : q11EdgeS003G013082P08LogP1 = N3.frac (130594490976081695469921) (6555657650848067858198881) := rfl
  have hBridge2 : q11EdgeS003G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt4 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge8 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge10 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130594490976081695469921 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 1 * 6555657650848067858198881 := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogP0 * (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130594490976081695469921 : Int) * 6555657650848067858198881 = (130594490976081695469921 : Int) * 6555657650848067858198881 := rfl
  have hBridge19 : (q11EdgeS003G013082P08LogP0 * (q11EdgeS003G013082P08LogY ^ 2)) = q11EdgeS003G013082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 0 q11EdgeS003G013082P08LogP0 q11EdgeS003G013082P08LogP1 q11EdgeS003G013082P08LogP0_exact hBridge19
theorem q11EdgeS003G013082P08LogP2_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P08LogP2 := by
  have hBridge1 : q11EdgeS003G013082P08LogP2 = N3.frac (17054921073301883389194762902015597613015746241) (42976647235122807585360437990289337331373349652161) := rfl
  have hBridge2 : q11EdgeS003G013082P08LogP1 = N3.frac (130594490976081695469921) (6555657650848067858198881) := rfl
  have hBridge3 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt4 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge8 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge10 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge9.trans hBridge8
  have hInt11 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42976647235122807585360437990289337331373349652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130594490976081695469921 : Int) * (130594490976081695469921 : Int) * (42976647235122807585360437990289337331373349652161 : Int) = (17054921073301883389194762902015597613015746241 : Int) * 6555657650848067858198881 * 6555657650848067858198881 := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogP1 * (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (17054921073301883389194762902015597613015746241) (42976647235122807585360437990289337331373349652161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42976647235122807585360437990289337331373349652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42976647235122807585360437990289337331373349652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17054921073301883389194762902015597613015746241 : Int) * 42976647235122807585360437990289337331373349652161 = (17054921073301883389194762902015597613015746241 : Int) * 42976647235122807585360437990289337331373349652161 := rfl
  have hBridge19 : (q11EdgeS003G013082P08LogP1 * (q11EdgeS003G013082P08LogY ^ 2)) = q11EdgeS003G013082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 1 q11EdgeS003G013082P08LogP1 q11EdgeS003G013082P08LogP2 q11EdgeS003G013082P08LogP1_exact hBridge19
theorem q11EdgeS003G013082P08LogP3_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P08LogP3 := by
  have hBridge1 : q11EdgeS003G013082P08LogP3 = N3.frac (2227278736205108354585548722764310144973304354541247388511130984316961) (281740186254731295409705643693022157889598857032118065217244087493309431841) := rfl
  have hBridge2 : q11EdgeS003G013082P08LogP2 = N3.frac (17054921073301883389194762902015597613015746241) (42976647235122807585360437990289337331373349652161) := rfl
  have hBridge3 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt4 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge8 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge10 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge9.trans hBridge8
  have hInt11 : (42976647235122807585360437990289337331373349652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (281740186254731295409705643693022157889598857032118065217244087493309431841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17054921073301883389194762902015597613015746241 : Int) * (130594490976081695469921 : Int) * (281740186254731295409705643693022157889598857032118065217244087493309431841 : Int) = (2227278736205108354585548722764310144973304354541247388511130984316961 : Int) * 42976647235122807585360437990289337331373349652161 * 6555657650848067858198881 := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogP2 * (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (2227278736205108354585548722764310144973304354541247388511130984316961) (281740186254731295409705643693022157889598857032118065217244087493309431841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (281740186254731295409705643693022157889598857032118065217244087493309431841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281740186254731295409705643693022157889598857032118065217244087493309431841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2227278736205108354585548722764310144973304354541247388511130984316961 : Int) * 281740186254731295409705643693022157889598857032118065217244087493309431841 = (2227278736205108354585548722764310144973304354541247388511130984316961 : Int) * 281740186254731295409705643693022157889598857032118065217244087493309431841 := rfl
  have hBridge19 : (q11EdgeS003G013082P08LogP2 * (q11EdgeS003G013082P08LogY ^ 2)) = q11EdgeS003G013082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 2 q11EdgeS003G013082P08LogP2 q11EdgeS003G013082P08LogP3 q11EdgeS003G013082P08LogP2_exact hBridge19
theorem q11EdgeS003G013082P08LogP4_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P08LogP4 := by
  have hBridge1 : q11EdgeS003G013082P08LogP4 = N3.frac (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081) (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921) := rfl
  have hBridge2 : q11EdgeS003G013082P08LogP3 = N3.frac (2227278736205108354585548722764310144973304354541247388511130984316961) (281740186254731295409705643693022157889598857032118065217244087493309431841) := rfl
  have hBridge3 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt4 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge8 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge10 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge9.trans hBridge8
  have hInt11 : (281740186254731295409705643693022157889598857032118065217244087493309431841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2227278736205108354585548722764310144973304354541247388511130984316961 : Int) * (130594490976081695469921 : Int) * (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 : Int) = (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081 : Int) * 281740186254731295409705643693022157889598857032118065217244087493309431841 * 6555657650848067858198881 := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogP3 * (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081) (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081 : Int) * 1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 = (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081 : Int) * 1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 := rfl
  have hBridge19 : (q11EdgeS003G013082P08LogP3 * (q11EdgeS003G013082P08LogY ^ 2)) = q11EdgeS003G013082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 3 q11EdgeS003G013082P08LogP3 q11EdgeS003G013082P08LogP4 q11EdgeS003G013082P08LogP3_exact hBridge19
theorem q11EdgeS003G013082P08LogP5_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P08LogP5 := by
  have hBridge1 : q11EdgeS003G013082P08LogP5 = N3.frac (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601) (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401) := rfl
  have hBridge2 : q11EdgeS003G013082P08LogP4 = N3.frac (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081) (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921) := rfl
  have hBridge3 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt4 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge8 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge10 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge9.trans hBridge8
  have hInt11 : (1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290870332816556666081023978218320616500683318957459418433944864202717291740546893410105630081 : Int) * (130594490976081695469921 : Int) * (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 : Int) = (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601 : Int) * 1846992207572188861772650469370536473408086781645142932890343029150080471537691474207350739691969921 * 6555657650848067858198881 := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogP4 * (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601) (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601 : Int) * 12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 = (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601 : Int) * 12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 := rfl
  have hBridge19 : (q11EdgeS003G013082P08LogP4 * (q11EdgeS003G013082P08LogY ^ 2)) = q11EdgeS003G013082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 4 q11EdgeS003G013082P08LogP4 q11EdgeS003G013082P08LogP5 q11EdgeS003G013082P08LogP4_exact hBridge19
theorem q11EdgeS003G013082P08LogP6_exact : (q11EdgeS003G013082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P08LogP6 := by
  have hBridge1 : q11EdgeS003G013082P08LogP6 = N3.frac (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521) (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281) := rfl
  have hBridge2 : q11EdgeS003G013082P08LogP5 = N3.frac (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601) (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401) := rfl
  have hBridge3 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hInt4 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge8 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge10 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge9.trans hBridge8
  have hInt11 : (12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37986063054221688980436457472596706644834658966520129498917856195200557286468856124904730005286623926675715088293601 : Int) * (130594490976081695469921 : Int) * (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 : Int) = (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521 : Int) * 12108248596627382564510437855914202376061717655268812634501797680592416674604378994232193691950599063920662283163577887858401 * 6555657650848067858198881 := rfl
  have hBridge15 : (q11EdgeS003G013082P08LogP5 * (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521) (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521 : Int) * 79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 = (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521 : Int) * 79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 := rfl
  have hBridge19 : (q11EdgeS003G013082P08LogP5 * (q11EdgeS003G013082P08LogY ^ 2)) = q11EdgeS003G013082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08LogY ^ 2) 5 q11EdgeS003G013082P08LogP5 q11EdgeS003G013082P08LogP6 q11EdgeS003G013082P08LogP5_exact hBridge19
def q11EdgeS003G013082P08LogPositive : QI := ⟨((39057386265 : Rat) / 137438953472), ((312459090161 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P08LogPositive_exact : logPos q11EdgeS003G013082P08LogArgument q11EdgeS003G013082P08LogK = q11EdgeS003G013082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P08LogArgument q11EdgeS003G013082P08LogK q11EdgeS003G013082P08LogDown q11EdgeS003G013082P08LogUp q11EdgeS003G013082P08LogY q11EdgeS003G013082P08LogH0 q11EdgeS003G013082P08LogP6 q11EdgeS003G013082P08LogPositive
    q11EdgeS003G013082P08LogDown_exact q11EdgeS003G013082P08LogUp_exact q11EdgeS003G013082P08LogY_exact q11EdgeS003G013082P08LogH0_exact q11EdgeS003G013082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P08LogDown = N3.frac (1460890225615) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P08LogUp = N3.frac (91305639101) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G013082P08LogY = N3.frac (361378597839) (2560401853391) := rfl
  have hBridge7 : q11EdgeS003G013082P08LogH0 = N3.frac (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396) (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055) := rfl
  have hBridge8 : q11EdgeS003G013082P08LogP6 = N3.frac (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521) (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1460890225615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1460890225614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2560401853391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560401853390 rfl
  have hInt15 : (0 : Int) * 2560401853391 ≤ (361378597839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361378597839 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G013082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361378597839 : Int) * (670429420838831505317482315810803264932124363277147291075675809258090872798267650583447235361259701165027080099993923730949396 : Int) * (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) = (242278844052749776594809431821386664289454341908666151000804921989020494477881669876078952177893049427753640951000144070310400214743955244 : Int) * 2560401853391 * 665953672814506041048074082075281130683394471039784694897598872432582917103240844682770653057282948515636425573996783832212055 := rfl
  have hBridge21 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0) = N3.frac (242278844052749776594809431821386664289454341908666151000804921989020494477881669876078952177893049427753640951000144070310400214743955244) (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (242278844052749776594809431821386664289454341908666151000804921989020494477881669876078952177893049427753640951000144070310400214743955244 : Int) * (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) = (484557688105499553189618863642773328578908683817332302001609843978040988955763339752157904355786098855507281902000288140620800429487910488 : Int) * 1 * 1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) = N3.frac (484557688105499553189618863642773328578908683817332302001609843978040988955763339752157904355786098855507281902000288140620800429487910488) (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (203238381460802516001880371721473638953326799134401533488844694383346631914466003609072845105379742184682875293881456684138955391943360975416043666825825355561871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361378597839 : Int) * (4960770568751424649530750963330605436985083427344717288680397010834904741580772888741272245350975871674894879332491093824561431739712275521 : Int) * (203238381460802516001880371721473638953326799134401533488844694383346631914466003609072845105379742184682875293881456684138955391943360975416043666825825355561871 : Int) = (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * 2560401853391 * 79377532550850681162390861379750302873196846850970298204246498717670726086549488881826705564638372533199877993292603818765298830927743877290224649281 := rfl
  have hBridge31 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) = N3.frac (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119) (203238381460802516001880371721473638953326799134401533488844694383346631914466003609072845105379742184682875293881456684138955391943360975416043666825825355561871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2560401853391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (361378597839 : Int) * (361378597839 : Int) * (6555657650848067858198881 : Int) = (130594490976081695469921 : Int) * 2560401853391 * 2560401853391 := rfl
  have hBridge36 : (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) = N3.frac (130594490976081695469921) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G013082P08LogY ^ 2) = (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogY) := pow_two q11EdgeS003G013082P08LogY
  have hBridge38 : (q11EdgeS003G013082P08LogY ^ 2) = N3.frac (130594490976081695469921) (6555657650848067858198881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6555657650848067858198881 - (130594490976081695469921 : Int) * 1) * (6555657650848067858198881 : Int) = (6425063159871986162728960 : Int) * 1 * 6555657650848067858198881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2)) = N3.frac (6425063159871986162728960) (6555657650848067858198881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (203238381460802516001880371721473638953326799134401533488844694383346631914466003609072845105379742184682875293881456684138955391943360975416043666825825355561871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6555657650848067858198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199189693382918726371395497981715043852281285059283901352376103214946225557255343064780562994126983370756778878015920805486259644640540901062107679737003754127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6425063159871986162728960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * 6555657650848067858198881 * (199189693382918726371395497981715043852281285059283901352376103214946225557255343064780562994126983370756778878015920805486259644640540901062107679737003754127360 : Int) = (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * 203238381460802516001880371721473638953326799134401533488844694383346631914466003609072845105379742184682875293881456684138955391943360975416043666825825355561871 * (6425063159871986162728960 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))) = N3.frac (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119) (199189693382918726371395497981715043852281285059283901352376103214946225557255343064780562994126983370756778878015920805486259644640540901062107679737003754127360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (199189693382918726371395497981715043852281285059283901352376103214946225557255343064780562994126983370756778878015920805486259644640540901062107679737003754127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * (99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 : Int) = (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * 1 * 199189693382918726371395497981715043852281285059283901352376103214946225557255343064780562994126983370756778878015920805486259644640540901062107679737003754127360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2)))) = N3.frac (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119) (99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G013082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G013082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G013082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((91305639101 : Int) * 1099511627776 - (1460890225615 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G013082P08LogUp - q11EdgeS003G013082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1460890225615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1460890225615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1460890225615 : Int) = (1 : Int) * 1099511627776 * (1460890225615 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G013082P08LogUp - q11EdgeS003G013082P08LogDown) / q11EdgeS003G013082P08LogDown) = N3.frac (1) (1460890225615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((484557688105499553189618863642773328578908683817332302001609843978040988955763339752157904355786098855507281902000288140620800429487910488 : Int) * 99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 - (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * 1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505) * (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) = (311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939 : Int) * 1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 * 99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) = N3.frac (311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939) (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G013082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939 : Int) * 1 + (0 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) * (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) = (311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogK : Rat) * L2.lo)) = N3.frac (311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939) (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((484557688105499553189618863642773328578908683817332302001609843978040988955763339752157904355786098855507281902000288140620800429487910488 : Int) * 99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 + (1792716312336368388781084772441112698212619320532270364687183658381364766231592346895226513673902846936194307950896731761275402061215532541075023199119 : Int) * 1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505) * (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) = (311331375087658407791851240360846234045243822628783292746098348460713060609247532535431832190546125512787924316091109554477383631625062324593627354442842683723557 : Int) * 1705109018146804878849654803876620858589133282077426807713407613932057077648423171618418347532850701870136736383571796339468929189332828505 * 99594846691459363185697748990857521926140642529641950676188051607473112778627671532390281497063491685378389439007960402743129822320270450531053839868501877063680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) = N3.frac (311331375087658407791851240360846234045243822628783292746098348460713060609247532535431832190546125512787924316091109554477383631625062324593627354442842683723557) (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1460890225615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((311331375087658407791851240360846234045243822628783292746098348460713060609247532535431832190546125512787924316091109554477383631625062324593627354442842683723557 : Int) * 1460890225615 + (1 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) * (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) = (311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 * 1460890225615 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogUp - q11EdgeS003G013082P08LogDown) / q11EdgeS003G013082P08LogDown)) = N3.frac (311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509) (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G013082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509 : Int) * 1 + (0 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) * (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Int) = (311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogUp - q11EdgeS003G013082P08LogDown) / q11EdgeS003G013082P08LogDown)) + ((q11EdgeS003G013082P08LogK : Rat) * L2.hi)) = N3.frac (311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509) (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (312459090120 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 ≤ (311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610102208149517750980507353680063467615800856328316157759836961237937505548686076491855155232586068118434729300437904200368085606147573298257298781248964278616064 rfl
  have hInt114 : (311331375048218648920451135807662369051539343268105667694388400437595020124857507678336800558851142211962061683494834779557655532877003479246885638539192173342939 : Int) * 1099511627776 < ((312459090120 : Int)+1) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485441105456535244062167885219369273571746211497745299678231606444266735016218310364437941235112340420727554528649660229806342439375401657584293457304556369084415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogK : Rat) * L2.lo))) = N3.frac (312459090120) 1099511627776 := root129_rdn_cert (312459090120 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((312459090161 : Int)-1) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 < (311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977383266611632238322935748777469806611451248090778035708638003704233798750595032623036696155039338011025709109740551314926747573258163920507171540041862620381183 rfl
  have hInt118 : (311331375088408322668682492582957211016358255202902385804403136027198847872485223836757175945612463017443279815629836806631302523344331860836962961788829404745509 : Int) * 1099511627776 ≤ (312459090161 : Int) * 1095543313606052995042675238899432741187547067826061457438068567682204240564904386856293096467698408539162283829087564430174428045522974955841592238553520647700480 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118160046994420756719739490121962934576095819735283421729430563977970441814309354233256400312659070528136574719347013115247680472264811035334420698511658027319296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogUp - q11EdgeS003G013082P08LogDown) / q11EdgeS003G013082P08LogDown)) + ((q11EdgeS003G013082P08LogK : Rat) * L2.hi))) = N3.frac (312459090161) 1099511627776 := root129_rup_cert (312459090161 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G013082P08LogPositive.lo = N3.frac (39057386265) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G013082P08LogPositive.hi = N3.frac (312459090161) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (312459090120 : Int) * 137438953472 = (39057386265 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogK : Rat) * L2.lo))) = q11EdgeS003G013082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (312459090161 : Int) * 1099511627776 = (312459090161 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P08LogY * q11EdgeS003G013082P08LogP6) / ((1 : Rat) - (q11EdgeS003G013082P08LogY ^ 2))))) + ((q11EdgeS003G013082P08LogUp - q11EdgeS003G013082P08LogDown) / q11EdgeS003G013082P08LogDown)) + ((q11EdgeS003G013082P08LogK : Rat) * L2.hi))) = q11EdgeS003G013082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G013082P08LogValue : QI := ⟨((39057386265 : Rat) / 137438953472), ((312459090161 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P08LogValue_exact : logI q11EdgeS003G013082P08LogArgument = q11EdgeS003G013082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P08LogArgument q11EdgeS003G013082P08LogK q11EdgeS003G013082P08LogPositive q11EdgeS003G013082P08LogValue q11EdgeS003G013082P08LogK_exact q11EdgeS003G013082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P08LogArgument = N3.frac (2131866607062890583476392263455577141799121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (2131866607062890583476392263455577141799121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2131866607062890583476392263455577141799120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P08LogPositive.lo = N3.frac (39057386265) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G013082P08LogPositive.hi = N3.frac (312459090161) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082P08LogValue.lo = N3.frac (39057386265) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G013082P08LogValue.hi = N3.frac (312459090161) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39057386265 : Int) * 137438953472 = (39057386265 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G013082P08LogPositive.lo = q11EdgeS003G013082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (312459090161 : Int) * 1099511627776 = (312459090161 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082P08LogPositive.hi = q11EdgeS003G013082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P08AtanMagnitude : Rat := ((1422127423010566989239 : Rat) / 330787242475000000000)
def q11EdgeS003G013082P08AtanReduced : Rat := ((330787242475000000000 : Rat) / 1422127423010566989239)
def q11EdgeS003G013082P08AtanRatio : Rat := ((-98978453110566989239 : Rat) / 6019296934517267956956)
def q11EdgeS003G013082P08AtanDown : Rat := ((-9039922875 : Rat) / 549755813888)
def q11EdgeS003G013082P08AtanUp : Rat := ((-18079845749 : Rat) / 1099511627776)
def q11EdgeS003G013082P08AtanIndex : Nat := 1
theorem q11EdgeS003G013082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P08AtanArgument = q11EdgeS003G013082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P08AtanArgument = N3.frac (1422127423010566989239) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (1422127423010566989239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1422127423010566989239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P08AtanMagnitude = N3.frac (1422127423010566989239) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1422127423010566989239 : Int) * 330787242475000000000 = (1422127423010566989239 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082P08AtanArgument = q11EdgeS003G013082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P08AtanMagnitude = q11EdgeS003G013082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P08AtanMagnitude = N3.frac (1422127423010566989239) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (1422127423010566989239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091340180535566989238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (1422127423010566989239 : Int) = (330787242475000000000 : Int) * 1 * (1422127423010566989239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P08AtanMagnitude) = N3.frac (330787242475000000000) (1422127423010566989239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P08AtanReduced = N3.frac (330787242475000000000) (1422127423010566989239) := rfl
  have hInt14 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 1422127423010566989239 = (330787242475000000000 : Int) * 1422127423010566989239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P08AtanMagnitude) = q11EdgeS003G013082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P08AtanIndex_exact : atIdx q11EdgeS003G013082P08AtanReduced = q11EdgeS003G013082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P08AtanReduced = N3.frac (330787242475000000000) (1422127423010566989239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1422127423010566989239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1422127423010566989238 rfl
  have hInt12 : (1 : Int) * 1422127423010566989239 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224170516789433010761 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1422127423010566989239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1422127423010566989238 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (330787242475000000000 : Int) * 8 < (3 : Int) * 1422127423010566989239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1620084329231700967716 rfl
  have hBridge25 : q11EdgeS003G013082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P08AtanIndex]
theorem q11EdgeS003G013082P08AtanRatio_exact : (q11EdgeS003G013082P08AtanReduced - (q11EdgeS003G013082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P08AtanReduced * ((q11EdgeS003G013082P08AtanIndex : Rat) / 4)) = q11EdgeS003G013082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P08AtanReduced = N3.frac (330787242475000000000) (1422127423010566989239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5688509692042267956956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 4 - (1 : Int) * 1422127423010566989239) * (5688509692042267956956 : Int) = (-98978453110566989239 : Int) * 1422127423010566989239 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P08AtanReduced - ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-98978453110566989239) (5688509692042267956956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (1 : Int) * (1422127423010566989239 : Int) = (82696810618750000000 : Int) * 1422127423010566989239 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P08AtanReduced * ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (82696810618750000000) (1422127423010566989239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1422127423010566989239 + (82696810618750000000 : Int) * 1) * (1422127423010566989239 : Int) = (1504824233629316989239 : Int) * 1 * 1422127423010566989239 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P08AtanReduced * ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1504824233629316989239) (1422127423010566989239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5688509692042267956956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1422127423010566989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6019296934517267956956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1504824233629316989239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-98978453110566989239 : Int) * 1422127423010566989239 * (6019296934517267956956 : Int) = (-98978453110566989239 : Int) * 5688509692042267956956 * (1504824233629316989239 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P08AtanReduced - ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P08AtanReduced * ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-98978453110566989239) (6019296934517267956956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P08AtanRatio = N3.frac (-98978453110566989239) (6019296934517267956956) := rfl
  have hInt35 : (6019296934517267956956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6019296934517267956956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-98978453110566989239 : Int) * 6019296934517267956956 = (-98978453110566989239 : Int) * 6019296934517267956956 := rfl
  have hBridge38 : ((q11EdgeS003G013082P08AtanReduced - ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P08AtanReduced * ((q11EdgeS003G013082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P08AtanDown_exact : rdn q11EdgeS003G013082P08AtanRatio = q11EdgeS003G013082P08AtanDown := by
  have hBridge1 : q11EdgeS003G013082P08AtanRatio = N3.frac (-98978453110566989239) (6019296934517267956956) := rfl
  have hInt2 : 0 < (6019296934517267956956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18079845750 : Int) * 6019296934517267956956 ≤ (-98978453110566989239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5170054528717754034536 rfl
  have hInt4 : (-98978453110566989239 : Int) * 1099511627776 < ((-18079845750 : Int)+1) * 6019296934517267956956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 849242405799513922419 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P08AtanRatio) = N3.frac (-18079845750) 1099511627776 := root129_rdn_cert (-18079845750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18079845750 : Int) * 549755813888 = (-9039922875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P08AtanRatio) = q11EdgeS003G013082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P08AtanUp_exact : rup q11EdgeS003G013082P08AtanRatio = q11EdgeS003G013082P08AtanUp := by
  have hBridge1 : q11EdgeS003G013082P08AtanRatio = N3.frac (-98978453110566989239) (6019296934517267956956) := rfl
  have hInt2 : 0 < (6019296934517267956956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18079845749 : Int)-1) * 6019296934517267956956 < (-98978453110566989239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5170054528717754034535 rfl
  have hInt4 : (-98978453110566989239 : Int) * 1099511627776 ≤ (-18079845749 : Int) * 6019296934517267956956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 849242405799513922420 rfl
  have hBridge5 : (rup q11EdgeS003G013082P08AtanRatio) = N3.frac (-18079845749) 1099511627776 := root129_rup_cert (-18079845749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P08AtanUp = N3.frac (-18079845749) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18079845749 : Int) * 1099511627776 = (-18079845749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P08AtanRatio) = q11EdgeS003G013082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P08AtanH0 : Rat := ((194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G013082P08AtanH1 : Rat := ((642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G013082P08AtanH2 : Rat := ((2125327406021792292005519331459375477670825416429404887010154438639636293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G013082P08AtanH3 : Rat := ((1004571113736733811253667741451329163941918107671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G013082P08AtanH4 : Rat := ((3323810522089956696051359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P08AtanP1 : Rat := ((81720205585948265625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082P08AtanP2 : Rat := ((6678192001009650115874276238945556640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082P08AtanP3 : Rat := ((545743223264943834949872342757872315273283320499420166015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082P08AtanP4 : Rat := ((44598248402349274654280722525917549022088156423876877893807163298130035400390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082P08AtanP5 : Rat := ((3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082P08AtanP6 : Rat := ((297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082P08AtanH6_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 6 0 = q11EdgeS003G013082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P08AtanH5_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 5 1 = q11EdgeS003G013082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-81720205585948265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH6)) = q11EdgeS003G013082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P08AtanDown ^ 2) 5 0 q11EdgeS003G013082P08AtanH6 q11EdgeS003G013082P08AtanH5 q11EdgeS003G013082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1f61e4a3c9e8f02 : q11EdgeS003G013082P08AtanH4 = N3.frac (3323810522089956696051359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanH4_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 4 2 = q11EdgeS003G013082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH4 = N3.frac (3323810522089956696051359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1f61e4a3c9e8f02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-81720205585948265625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-81720205585948265625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH5) = N3.frac (-81720205585948265625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-81720205585948265625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323810522089956696051359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH5)) = N3.frac (3323810522089956696051359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323810522089956696051359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323810522089956696051359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH5)) = q11EdgeS003G013082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P08AtanDown ^ 2) 4 1 q11EdgeS003G013082P08AtanH5 q11EdgeS003G013082P08AtanH4 q11EdgeS003G013082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_016f63185dd9e14a : q11EdgeS003G013082P08AtanH3 = N3.frac (1004571113736733811253667741451329163941918107671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanH3_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 3 3 = q11EdgeS003G013082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH3 = N3.frac (1004571113736733811253667741451329163941918107671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_016f63185dd9e14a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P08AtanH4 = N3.frac (3323810522089956696051359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1f61e4a3c9e8f02
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-81720205585948265625 : Int) * (3323810522089956696051359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-30180275465992144480797291587916010219359375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH4) = N3.frac (-30180275465992144480797291587916010219359375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-30180275465992144480797291587916010219359375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004571113736733811253667741451329163941918107671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH4)) = N3.frac (1004571113736733811253667741451329163941918107671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004571113736733811253667741451329163941918107671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004571113736733811253667741451329163941918107671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH4)) = q11EdgeS003G013082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P08AtanDown ^ 2) 3 2 q11EdgeS003G013082P08AtanH4 q11EdgeS003G013082P08AtanH3 q11EdgeS003G013082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5efa5375b01d196c : q11EdgeS003G013082P08AtanH2 = N3.frac (2125327406021792292005519331459375477670825416429404887010154438639636293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanH2_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 2 4 = q11EdgeS003G013082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH2 = N3.frac (2125327406021792292005519331459375477670825416429404887010154438639636293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5efa5375b01d196c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P08AtanH3 = N3.frac (1004571113736733811253667741451329163941918107671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_016f63185dd9e14a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-81720205585948265625 : Int) * (1004571113736733811253667741451329163941918107671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-82093757940270904877094824389672336823229399814834395980604458109375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH3) = N3.frac (-82093757940270904877094824389672336823229399814834395980604458109375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-82093757940270904877094824389672336823229399814834395980604458109375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125327406021792292005519331459375477670825416429404887010154438639636293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH3)) = N3.frac (2125327406021792292005519331459375477670825416429404887010154438639636293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125327406021792292005519331459375477670825416429404887010154438639636293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125327406021792292005519331459375477670825416429404887010154438639636293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH3)) = q11EdgeS003G013082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P08AtanDown ^ 2) 2 3 q11EdgeS003G013082P08AtanH3 q11EdgeS003G013082P08AtanH2 q11EdgeS003G013082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15983d05dc6d736d : q11EdgeS003G013082P08AtanH1 = N3.frac (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanH1_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 1 5 = q11EdgeS003G013082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH1 = N3.frac (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15983d05dc6d736d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P08AtanH2 = N3.frac (2125327406021792292005519331459375477670825416429404887010154438639636293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5efa5375b01d196c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-81720205585948265625 : Int) * (2125327406021792292005519331459375477670825416429404887010154438639636293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-34736438511510201602772055070590143680652667367339480562689966320358016814738087052830865625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH2) = N3.frac (-34736438511510201602772055070590143680652667367339480562689966320358016814738087052830865625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-34736438511510201602772055070590143680652667367339480562689966320358016814738087052830865625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH2)) = N3.frac (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH2)) = q11EdgeS003G013082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P08AtanDown ^ 2) 1 4 q11EdgeS003G013082P08AtanH2 q11EdgeS003G013082P08AtanH1 q11EdgeS003G013082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_329d408e00bbaa1f : q11EdgeS003G013082P08AtanH0 = N3.frac (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanH0_exact : hsum (-q11EdgeS003G013082P08AtanDown ^ 2) 0 6 = q11EdgeS003G013082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge8 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (-81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P08AtanH0 = N3.frac (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_329d408e00bbaa1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P08AtanH1 = N3.frac (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15983d05dc6d736d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-81720205585948265625 : Int) * (642360641332551705115569306393598826539302761612984947518945538703815952844514076175435572614517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-17497947890005900736571744292765660686121572749606311545687942761556353060352097189630673063082107406129994282359375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH1) = N3.frac (-17497947890005900736571744292765660686121572749606311545687942761556353060352097189630673063082107406129994282359375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-17497947890005900736571744292765660686121572749606311545687942761556353060352097189630673063082107406129994282359375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH1)) = N3.frac (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P08AtanDown ^ 2)) * q11EdgeS003G013082P08AtanH1)) = q11EdgeS003G013082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P08AtanDown ^ 2) 0 5 q11EdgeS003G013082P08AtanH1 q11EdgeS003G013082P08AtanH0 q11EdgeS003G013082P08AtanH1_exact hBridge33
theorem q11EdgeS003G013082P08AtanP0_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce99aaa304e4867f : q11EdgeS003G013082P08AtanP1 = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanP1_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP1 = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce99aaa304e4867f
  have hBridge2 : q11EdgeS003G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge10 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (81720205585948265625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08AtanP0 * (q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81720205585948265625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (81720205585948265625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P08AtanP0 * (q11EdgeS003G013082P08AtanDown ^ 2)) = q11EdgeS003G013082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08AtanDown ^ 2) 0 q11EdgeS003G013082P08AtanP0 q11EdgeS003G013082P08AtanP1 q11EdgeS003G013082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a3bbac4983aced7 : q11EdgeS003G013082P08AtanP2 = N3.frac (6678192001009650115874276238945556640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanP2_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP2 = N3.frac (6678192001009650115874276238945556640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a3bbac4983aced7
  have hBridge2 : q11EdgeS003G013082P08AtanP1 = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce99aaa304e4867f
  have hBridge3 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge10 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81720205585948265625 : Int) * (81720205585948265625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6678192001009650115874276238945556640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08AtanP1 * (q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (6678192001009650115874276238945556640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6678192001009650115874276238945556640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6678192001009650115874276238945556640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P08AtanP1 * (q11EdgeS003G013082P08AtanDown ^ 2)) = q11EdgeS003G013082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08AtanDown ^ 2) 1 q11EdgeS003G013082P08AtanP1 q11EdgeS003G013082P08AtanP2 q11EdgeS003G013082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54d50cf3f1c7bca2 : q11EdgeS003G013082P08AtanP3 = N3.frac (545743223264943834949872342757872315273283320499420166015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanP3_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP3 = N3.frac (545743223264943834949872342757872315273283320499420166015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54d50cf3f1c7bca2
  have hBridge2 : q11EdgeS003G013082P08AtanP2 = N3.frac (6678192001009650115874276238945556640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a3bbac4983aced7
  have hBridge3 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge10 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6678192001009650115874276238945556640625 : Int) * (81720205585948265625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (545743223264943834949872342757872315273283320499420166015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08AtanP2 * (q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (545743223264943834949872342757872315273283320499420166015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545743223264943834949872342757872315273283320499420166015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (545743223264943834949872342757872315273283320499420166015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P08AtanP2 * (q11EdgeS003G013082P08AtanDown ^ 2)) = q11EdgeS003G013082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08AtanDown ^ 2) 2 q11EdgeS003G013082P08AtanP2 q11EdgeS003G013082P08AtanP3 q11EdgeS003G013082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5a8cc00524d9c21 : q11EdgeS003G013082P08AtanP4 = N3.frac (44598248402349274654280722525917549022088156423876877893807163298130035400390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanP4_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP4 = N3.frac (44598248402349274654280722525917549022088156423876877893807163298130035400390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5a8cc00524d9c21
  have hBridge2 : q11EdgeS003G013082P08AtanP3 = N3.frac (545743223264943834949872342757872315273283320499420166015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54d50cf3f1c7bca2
  have hBridge3 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge10 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (545743223264943834949872342757872315273283320499420166015625 : Int) * (81720205585948265625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (44598248402349274654280722525917549022088156423876877893807163298130035400390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08AtanP3 * (q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (44598248402349274654280722525917549022088156423876877893807163298130035400390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44598248402349274654280722525917549022088156423876877893807163298130035400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (44598248402349274654280722525917549022088156423876877893807163298130035400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P08AtanP3 * (q11EdgeS003G013082P08AtanDown ^ 2)) = q11EdgeS003G013082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08AtanDown ^ 2) 3 q11EdgeS003G013082P08AtanP3 q11EdgeS003G013082P08AtanP4 q11EdgeS003G013082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca44ee0ceb2c2dfd : q11EdgeS003G013082P08AtanP5 = N3.frac (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanP5_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP5 = N3.frac (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca44ee0ceb2c2dfd
  have hBridge2 : q11EdgeS003G013082P08AtanP4 = N3.frac (44598248402349274654280722525917549022088156423876877893807163298130035400390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5a8cc00524d9c21
  have hBridge3 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge10 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44598248402349274654280722525917549022088156423876877893807163298130035400390625 : Int) * (81720205585948265625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08AtanP4 * (q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P08AtanP4 * (q11EdgeS003G013082P08AtanDown ^ 2)) = q11EdgeS003G013082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08AtanDown ^ 2) 4 q11EdgeS003G013082P08AtanP4 q11EdgeS003G013082P08AtanP5 q11EdgeS003G013082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b52b8ef512236361 : q11EdgeS003G013082P08AtanP6 = N3.frac (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanP6_exact : (q11EdgeS003G013082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P08AtanP6 = N3.frac (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b52b8ef512236361
  have hBridge2 : q11EdgeS003G013082P08AtanP5 = N3.frac (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca44ee0ceb2c2dfd
  have hBridge3 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9039922875 : Int) * (-9039922875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81720205585948265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P08AtanDown ^ 2) = (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanDown) := pow_two q11EdgeS003G013082P08AtanDown
  have hBridge10 : (q11EdgeS003G013082P08AtanDown ^ 2) = N3.frac (81720205585948265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3644578028213171507618609431518660765115850632274755428666248555607872872317628003656864166259765625 : Int) * (81720205585948265625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P08AtanP5 * (q11EdgeS003G013082P08AtanDown ^ 2)) = N3.frac (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P08AtanP5 * (q11EdgeS003G013082P08AtanDown ^ 2)) = q11EdgeS003G013082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P08AtanDown ^ 2) 5 q11EdgeS003G013082P08AtanP5 q11EdgeS003G013082P08AtanP6 q11EdgeS003G013082P08AtanP5_exact hBridge19
def q11EdgeS003G013082P08AtanSeries : QI := ⟨((-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375 : Rat) / (1001 * 2 ^ 507)), ((-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G013082P08AtanShifted : QI := ⟨((45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G013082P08AtanPositive : QI := ⟨((268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909 : Rat) / (477313995361328125 * 2 ^ 507)), ((268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G013082P08AtanValue : QI := ⟨((1475830153993 : Rat) / 1099511627776), ((1475830153995 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a57ad0427876df08 : q11EdgeS003G013082P08AtanSeries.lo = N3.frac (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e18510cda8538d6 : q11EdgeS003G013082P08AtanSeries.hi = N3.frac (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanSeries_exact : atser q11EdgeS003G013082P08AtanRatio = q11EdgeS003G013082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P08AtanRatio q11EdgeS003G013082P08AtanDown q11EdgeS003G013082P08AtanUp q11EdgeS003G013082P08AtanH0 q11EdgeS003G013082P08AtanP6 q11EdgeS003G013082P08AtanSeries
    q11EdgeS003G013082P08AtanDown_exact q11EdgeS003G013082P08AtanUp_exact q11EdgeS003G013082P08AtanH0_exact q11EdgeS003G013082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P08AtanDown = N3.frac (-9039922875) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082P08AtanUp = N3.frac (-18079845749) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P08AtanH0 = N3.frac (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_329d408e00bbaa1f
  have hBridge7 : q11EdgeS003G013082P08AtanP6 = N3.frac (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b52b8ef512236361
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9039922875 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9039922874 rfl
  have hBridge11 : q11EdgeS003G013082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-9039922875 : Int) * (194155588587941987657374537869214963170746833552104114868103501953361360536877901795859873431009782170488932741949629873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-1755151546585225723396867747326470103859516831461483492377796455175798546258444825526397250123590064191770053028286931186716044875 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanH0) = N3.frac (-1755151546585225723396867747326470103859516831461483492377796455175798546258444825526397250123590064191770053028286931186716044875) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P08AtanDown) = N3.frac (9039922875) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9039922875) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9039922875 : Int) * (297835665739610333869241987228429089423350647561240810133421300443271018873329862702580892180572845973074436187744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) = N3.frac (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) / (13 : Rat)) = N3.frac (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1755151546585225723396867747326470103859516831461483492377796455175798546258444825526397250123590064191770053028286931186716044875 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanH0) - (((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) / (13 : Rat))) = N3.frac (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1755151546585225723396867747326470103859516831461483492377796455175798546258444825526397250123590064191770053028286931186716044875 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2692411447710357250730947899256733975793568078034923762908647015889373323337571353265670328761069100915847229771316051483154296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-6896006071511141024437750088593471966284733814345429431137682017025334130211568965492888904341900526107371299348825388147444536676061965088566159224996625 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanH0) + (((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) / (13 : Rat))) = N3.frac (-6896006071511141024437750088593471966284733814345429431137682017025334130211568965492888904341900526107371299348825388147444536676061965088566159224996625) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18079845749 : Int) * 549755813888 - (-9039922875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G013082P08AtanUp - q11EdgeS003G013082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-6896006071511141024437750088593471966284733814345429431137682017025334130211568965492888904341900526107371299348825388147444536676061965088566159224996625 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanH0) + (((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P08AtanUp - q11EdgeS003G013082P08AtanDown)) = N3.frac (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P08AtanSeries.lo = N3.frac (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a57ad0427876df08
  have hBridge53 : q11EdgeS003G013082P08AtanSeries.hi = N3.frac (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e18510cda8538d6
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanH0) - (((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) / (13 : Rat))) = q11EdgeS003G013082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P08AtanDown * q11EdgeS003G013082P08AtanH0) + (((-q11EdgeS003G013082P08AtanDown) * q11EdgeS003G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P08AtanUp - q11EdgeS003G013082P08AtanDown)) = q11EdgeS003G013082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ec288cc141f6b2a2 : q11EdgeS003G013082P08AtanShifted.lo = N3.frac (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84988a1b234b26e6 : q11EdgeS003G013082P08AtanShifted.hi = N3.frac (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanShifted_exact : atanS q11EdgeS003G013082P08AtanReduced = q11EdgeS003G013082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P08AtanReduced q11EdgeS003G013082P08AtanRatio q11EdgeS003G013082P08AtanIndex q11EdgeS003G013082P08AtanSeries q11EdgeS003G013082P08AtanShifted
    q11EdgeS003G013082P08AtanIndex_exact q11EdgeS003G013082P08AtanRatio_exact q11EdgeS003G013082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P08AtanSeries.lo = N3.frac (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a57ad0427876df08
  have hBridge9 : q11EdgeS003G013082P08AtanSeries.hi = N3.frac (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e18510cda8538d6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-6896006071511141024438164719956419361301346380321914968169954226509351508471056897133335867833694512095774212579454592788985577149446747760494564986715375 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P08AtanSeries.lo) = N3.frac (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-6896006071129687130533171448015715761814157706916920307503937373225283334730001935395405336746633630457157009415843606158610548697748558880684375339303697 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P08AtanSeries.hi) = N3.frac (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P08AtanShifted.lo = N3.frac (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec288cc141f6b2a2
  have hBridge21 : q11EdgeS003G013082P08AtanShifted.hi = N3.frac (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84988a1b234b26e6
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P08AtanSeries.lo) = q11EdgeS003G013082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P08AtanSeries.hi) = q11EdgeS003G013082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6fb8e8bbbc60e706 : q11EdgeS003G013082P08AtanPositive.lo = N3.frac (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a8ba9a8a3a37261 : q11EdgeS003G013082P08AtanPositive.hi = N3.frac (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P08AtanPositive_exact : atanP q11EdgeS003G013082P08AtanMagnitude = q11EdgeS003G013082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P08AtanMagnitude q11EdgeS003G013082P08AtanReduced q11EdgeS003G013082P08AtanShifted q11EdgeS003G013082P08AtanPositive
    q11EdgeS003G013082P08AtanReduced_exact q11EdgeS003G013082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P08AtanMagnitude = N3.frac (1422127423010566989239) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (1422127423010566989239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091340180535566989238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P08AtanShifted.lo = N3.frac (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec288cc141f6b2a2
  have hBridge24 : q11EdgeS003G013082P08AtanShifted.hi = N3.frac (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84988a1b234b26e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (45705427150802231337136617252318060185520020542074223709004188166630885474957030320298304559660057347130576909249153622521689717292093851454346395356198137442551784538811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P08AtanShifted.hi) = N3.frac (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (45705427150620339945981460518062394725634762529133221860298684379859645343371487033707359605160556517255210477086545531965910905560998431362551348101238036657165815774533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P08AtanShifted.lo) = N3.frac (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P08AtanPositive.lo = N3.frac (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6fb8e8bbbc60e706
  have hBridge46 : q11EdgeS003G013082P08AtanPositive.hi = N3.frac (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a8ba9a8a3a37261
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P08AtanShifted.hi) = q11EdgeS003G013082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P08AtanShifted.lo) = q11EdgeS003G013082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P08AtanValue_exact : atanI q11EdgeS003G013082P08AtanArgument = q11EdgeS003G013082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P08AtanArgument q11EdgeS003G013082P08AtanMagnitude q11EdgeS003G013082P08AtanPositive q11EdgeS003G013082P08AtanValue
    q11EdgeS003G013082P08AtanMagnitude_exact q11EdgeS003G013082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P08AtanArgument = N3.frac (1422127423010566989239) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (1422127423010566989239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1422127423010566989239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P08AtanPositive.lo = N3.frac (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6fb8e8bbbc60e706
  have hBridge10 : q11EdgeS003G013082P08AtanPositive.hi = N3.frac (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a8ba9a8a3a37261
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1475830153993 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153813985234171335228976821465163337316656259192366671617028332984135076174431479547060600180609335385099742483692720281858490882165630032762048070103172440225656428560384 rfl
  have hInt13 : (268440799228056505234762371298373650656079274351750735029708137227691721325508215618946025243127043231844531950313740995672608452463387043281761623016942923531364769987909 : Int) * 1099511627776 < ((1475830153993 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46177713893272391082253823464306068894821932219322040191612698477304738901317985140326690006050214255283410031669073607315488231752294677100125765160827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P08AtanPositive.lo) = N3.frac (1475830153993) 1099511627776 := root129_rdn_cert (1475830153993 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1475830153995 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153813986773641112022119618035734831080562221180964464522317348313109659550757371896402316137625934824633853062026277435011855732181270670010512812333771359772639003410431 rfl
  have hInt17 : (268440799228238396626917486528266534747520685589339083909471031971521405016136964062844169273005291385156834833409646834430303026771291432819426565841492647866061607928507 : Int) * 1099511627776 ≤ (1475830153995 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46177712353802614289111026893734575130915970230724247286323683148330155524992092790984974049033614815749299453335516454162123381736654039851661022930228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G013082P08AtanPositive.hi) = N3.frac (1475830153995) 1099511627776 := root129_rup_cert (1475830153995 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P08AtanValue.lo = N3.frac (1475830153993) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082P08AtanValue.hi = N3.frac (1475830153995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1475830153993 : Int) * 1099511627776 = (1475830153993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P08AtanPositive.lo) = q11EdgeS003G013082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1475830153995 : Int) * 1099511627776 = (1475830153995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P08AtanPositive.hi) = q11EdgeS003G013082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P08 : EV := ⟨⟨((-336814837175 : Rat) / 549755813888), ((-673629674325 : Rat) / 1099511627776)⟩, ⟨((39057386265 : Rat) / 274877906944), ((312459090161 : Rat) / 2199023255552)⟩, ⟨((1475830153993 : Rat) / 1099511627776), ((1475830153995 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082P08AtU_exact : edge q11EdgeS003G013082P08U q11EdgeS003G013082Y = q11EdgeS003G013082P08 := by
  refine q11Edge082_exact q11EdgeS003G013082P08U q11EdgeS003G013082Y q11EdgeS003G013082P08LogArgument q11EdgeS003G013082P08AtanArgument q11EdgeS003G013082P08LogValue q11EdgeS003G013082P08AtanValue q11EdgeS003G013082P08
    q11EdgeS003G013082P08LogArgument_exact q11EdgeS003G013082P08AtanArgument_exact q11EdgeS003G013082P08LogValue_exact q11EdgeS003G013082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P08U = N3.frac (1422127423010566989239) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (1422127423010566989239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1422127423010566989239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P08LogValue.lo = N3.frac (39057386265) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G013082P08LogValue.hi = N3.frac (312459090161) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39057386265 : Int) * (274877906944 : Int) = (39057386265 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) = N3.frac (39057386265) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (312459090161 : Int) * (2199023255552 : Int) = (312459090161 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) = N3.frac (312459090161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P08AtanValue.lo = N3.frac (1475830153993) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082P08AtanValue.hi = N3.frac (1475830153995) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39057386265 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235820520679 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235820520679) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (348185731803655794031769681920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1422127423010566989239 : Int) * (-235820520679 : Int) * (348185731803655794031769681920000 : Int) = (-335366829366236393121350369973281 : Int) * 1266692313233418805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) - (1 : Rat))) = N3.frac (-335366829366236393121350369973281) (348185731803655794031769681920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1475830153993 : Int) * (4352321647545697425397121024 : Int) = (1525580584377497126414609375 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.lo) = N3.frac (1525580584377497126414609375) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (348185731803655794031769681920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (348185731803655794031769681920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-335366829366236393121350369973281 : Int) * 4352321647545697425397121024 + (1525580584377497126414609375 : Int) * 348185731803655794031769681920000) * (348185731803655794031769681920000 : Int) = (-213320382616036623008181619973281 : Int) * 348185731803655794031769681920000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.lo)) = N3.frac (-213320382616036623008181619973281) (348185731803655794031769681920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((312459090161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1886564165391 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1886564165391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1422127423010566989239 : Int) * (-1886564165391 : Int) * (2785485854429246352254157455360000 : Int) = (-2682934634871583920627369713227449 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2682934634871583920627369713227449) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1475830153995 : Int) * (4352321647545697425397121024 : Int) = (1525580584379564546680078125 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.hi) = N3.frac (1525580584379564546680078125) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2682934634871583920627369713227449 : Int) * 4352321647545697425397121024 + (1525580584379564546680078125 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (-1706563060868662610752119713227449 : Int) * 2785485854429246352254157455360000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.hi)) = N3.frac (-1706563060868662610752119713227449) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (348185731803655794031769681920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-673629674350 : Int) * 348185731803655794031769681920000 ≤ (-213320382616036623008181619973281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255530107755857643305856814546944 rfl
  have hInt80 : (-213320382616036623008181619973281 : Int) * 1099511627776 < ((-673629674350 : Int)+1) * 348185731803655794031769681920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92655624047798150725912867373055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.lo))) = N3.frac (-673629674350) 1099511627776 := root129_rdn_cert (-673629674350 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-673629674325 : Int)-1) * 2785485854429246352254157455360000 < (-1706563060868662610752119713227449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756869182378537100550914573336575 rfl
  have hInt84 : (-1706563060868662610752119713227449 : Int) * 1099511627776 ≤ (-673629674325 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028616672050709251703242882023424 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.hi))) = N3.frac (-673629674325) 1099511627776 := root129_rup_cert (-673629674325 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P08.g.lo = N3.frac (-336814837175) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-673629674350 : Int) * 549755813888 = (-336814837175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.lo))) = q11EdgeS003G013082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P08.g.hi = N3.frac (-673629674325) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-673629674325 : Int) * 1099511627776 = (-673629674325 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P08AtanValue.hi))) = q11EdgeS003G013082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P08.l.lo = N3.frac (39057386265) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39057386265 : Int) * 274877906944 = (39057386265 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.lo) = q11EdgeS003G013082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P08.l.hi = N3.frac (312459090161) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (312459090161 : Int) * 2199023255552 = (312459090161 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P08LogValue.hi) = q11EdgeS003G013082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P08.a.lo = N3.frac (1475830153993) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1475830153993 : Int) * 1099511627776 = (1475830153993 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082P08AtanValue.lo = q11EdgeS003G013082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P08.a.hi = N3.frac (1475830153995) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1475830153995 : Int) * 1099511627776 = (1475830153995 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082P08AtanValue.hi = q11EdgeS003G013082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P08_exact : edge (q11EdgeS003G013082X - pinnedEdge 8) q11EdgeS003G013082Y = q11EdgeS003G013082P08 := by
  rw [q11EdgeS003G013082P08U_exact]
  exact q11EdgeS003G013082P08AtU_exact

end Li2Lean.P0.Q11Data
end
