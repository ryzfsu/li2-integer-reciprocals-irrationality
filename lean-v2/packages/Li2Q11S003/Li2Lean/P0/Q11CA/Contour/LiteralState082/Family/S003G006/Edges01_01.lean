/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082P01U : Rat := ((5066061810124616202527 : Rat) / 2523682768231880802500)
def q11EdgeS003G006082P01LogArgument : Rat := ((25975469276215118160049674585672250281185729 : Rat) / 6368974714670528995052291346568044006250000)
def q11EdgeS003G006082P01AtanArgument : Rat := ((5066061810124616202527 : Rat) / 557213614525000000000)
theorem q11EdgeS003G006082P01U_exact : q11EdgeS003G006082X - pinnedEdge 1 = q11EdgeS003G006082P01U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (12 : Int) * 5047365536463761605000) * (2523682768231880802500 : Int) = (5066061810124616202527 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 1) = N3.frac (5066061810124616202527) (2523682768231880802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P01U = N3.frac (5066061810124616202527) (2523682768231880802500) := rfl
  have hInt9 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5066061810124616202527 : Int) * 2523682768231880802500 = (5066061810124616202527 : Int) * 2523682768231880802500 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 1) = q11EdgeS003G006082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P01LogArgument_exact : q11EdgeS003G006082P01U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P01LogArgument := by
  have hBridge1 : q11EdgeS003G006082P01U = N3.frac (5066061810124616202527) (2523682768231880802500) := rfl
  have hInt2 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5066061810124616202527 : Int) * (5066061810124616202527 : Int) * (6368974714670528995052291346568044006250000 : Int) = (25664982264003102869074049585672250281185729 : Int) * 2523682768231880802500 * 2523682768231880802500 := rfl
  have hBridge6 : (q11EdgeS003G006082P01U * q11EdgeS003G006082P01U) = N3.frac (25664982264003102869074049585672250281185729) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01U ^ 2) = (q11EdgeS003G006082P01U * q11EdgeS003G006082P01U) := pow_two q11EdgeS003G006082P01U
  have hBridge8 : (q11EdgeS003G006082P01U ^ 2) = N3.frac (25664982264003102869074049585672250281185729) (6368974714670528995052291346568044006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25664982264003102869074049585672250281185729 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 6368974714670528995052291346568044006250000) * (6368974714670528995052291346568044006250000 : Int) = (25975469276215118160049674585672250281185729 : Int) * 6368974714670528995052291346568044006250000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P01U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (25975469276215118160049674585672250281185729) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P01LogArgument = N3.frac (25975469276215118160049674585672250281185729) (6368974714670528995052291346568044006250000) := rfl
  have hInt23 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25975469276215118160049674585672250281185729 : Int) * 6368974714670528995052291346568044006250000 = (25975469276215118160049674585672250281185729 : Int) * 6368974714670528995052291346568044006250000 := rfl
  have hBridge26 : ((q11EdgeS003G006082P01U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P01AtanArgument_exact : q11EdgeS003G006082P01U / q11EdgeS003G006082Y = q11EdgeS003G006082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P01U = N3.frac (5066061810124616202527) (2523682768231880802500) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5066061810124616202527 : Int) * 1009473107292752321 * (557213614525000000000 : Int) = (5066061810124616202527 : Int) * 2523682768231880802500 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P01U / q11EdgeS003G006082Y) = N3.frac (5066061810124616202527) (557213614525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P01AtanArgument = N3.frac (5066061810124616202527) (557213614525000000000) := rfl
  have hInt10 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066061810124616202527 : Int) * 557213614525000000000 = (5066061810124616202527 : Int) * 557213614525000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P01U / q11EdgeS003G006082Y) = q11EdgeS003G006082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P01LogK : Int := 2
def q11EdgeS003G006082P01LogDown : Rat := ((1121072534655 : Rat) / 1099511627776)
def q11EdgeS003G006082P01LogUp : Rat := ((8758379177 : Rat) / 8589934592)
def q11EdgeS003G006082P01LogY : Rat := ((21560906879 : Rat) / 2220584162431)
theorem q11EdgeS003G006082P01LogK_exact : logRed q11EdgeS003G006082P01LogArgument = q11EdgeS003G006082P01LogK := by
  have hBridge1 : q11EdgeS003G006082P01LogArgument = N3.frac (25975469276215118160049674585672250281185729) (6368974714670528995052291346568044006250000) := rfl
  have hInt2 : (6368974714670528995052291346568044006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-133143665630579483301436022391747903545631 : Int) * 25975469276215118160049674585672250281185729 + (543018201649224934557993993324845677006390 : Int) * 6368974714670528995052291346568044006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P01LogArgument.num = (25975469276215118160049674585672250281185729 : Int) ∧ q11EdgeS003G006082P01LogArgument.den = (6368974714670528995052291346568044006250000 : Nat) := N3.canonical hInt2 (-133143665630579483301436022391747903545631) (543018201649224934557993993324845677006390) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25975469276215118160049674585672250281185729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25975469276215118160049674585672250281185729 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25975469276215118160049674585672250281185729 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6368974714670528995052291346568044006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6368974714670528995052291346568044006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6368974714670528995052291346568044006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25975469276215118160049674585672250281185729 : Int) * 1 * (25475898858682115980209165386272176025000000 : Int) = (25975469276215118160049674585672250281185729 : Int) * 6368974714670528995052291346568044006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P01LogArgument / pow2z (2 : Int)) = N3.frac (25975469276215118160049674585672250281185729) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25975469276215118160049674585672250281185729 : Int) * 3 ≤ (4 : Int) * 25475898858682115980209165386272176025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23977187606083109440687637788071953256442813 rfl
  have hBridge42 : (q11EdgeS003G006082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt45 : (2 : Int) * 25475898858682115980209165386272176025000000 ≤ (25975469276215118160049674585672250281185729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26974610111281122519730692984472398793557187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25975469276215118160049674585672250281185729 : Int) - (Nat.log2 6368974714670528995052291346568044006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G006082P01LogDown_exact : rdn (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK) = q11EdgeS003G006082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogArgument = N3.frac (25975469276215118160049674585672250281185729) (6368974714670528995052291346568044006250000) := rfl
  have hInt10 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25975469276215118160049674585672250281185729 : Int) * 1 * (25475898858682115980209165386272176025000000 : Int) = (25975469276215118160049674585672250281185729 : Int) * 6368974714670528995052291346568044006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK) = N3.frac (25975469276215118160049674585672250281185729) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25475898858682115980209165386272176025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1121072534655 : Int) * 25475898858682115980209165386272176025000000 ≤ (25975469276215118160049674585672250281185729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19579713644626940061353755850321953796208704 rfl
  have hInt18 : (25975469276215118160049674585672250281185729 : Int) * 1099511627776 < ((1121072534655 : Int)+1) * 25475898858682115980209165386272176025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5896185214055175918855409535950222228791295 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK)) = N3.frac (1121072534655) 1099511627776 := root129_rdn_cert (1121072534655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P01LogDown = N3.frac (1121072534655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121072534655 : Int) * 1099511627776 = (1121072534655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK)) = q11EdgeS003G006082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P01LogUp_exact : rup (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK) = q11EdgeS003G006082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogArgument = N3.frac (25975469276215118160049674585672250281185729) (6368974714670528995052291346568044006250000) := rfl
  have hInt10 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25975469276215118160049674585672250281185729 : Int) * 1 * (25475898858682115980209165386272176025000000 : Int) = (25975469276215118160049674585672250281185729 : Int) * 6368974714670528995052291346568044006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK) = N3.frac (25975469276215118160049674585672250281185729) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25475898858682115980209165386272176025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1121072534656 : Int)-1) * 25475898858682115980209165386272176025000000 < (25975469276215118160049674585672250281185729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19579713644626940061353755850321953796208703 rfl
  have hInt18 : (25975469276215118160049674585672250281185729 : Int) * 1099511627776 ≤ (1121072534656 : Int) * 25475898858682115980209165386272176025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5896185214055175918855409535950222228791296 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK)) = N3.frac (1121072534656) 1099511627776 := root129_rup_cert (1121072534656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P01LogUp = N3.frac (8758379177) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121072534656 : Int) * 8589934592 = (8758379177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P01LogArgument / pow2z q11EdgeS003G006082P01LogK)) = q11EdgeS003G006082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P01LogY_exact : logCoordinate q11EdgeS003G006082P01LogDown = q11EdgeS003G006082P01LogY := by
  have hBridge1 : q11EdgeS003G006082P01LogDown = N3.frac (1121072534655) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1121072534655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (21560906879 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P01LogDown - (1 : Rat)) = N3.frac (21560906879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1121072534655 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2220584162431 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P01LogDown + (1 : Rat)) = N3.frac (2220584162431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21560906879 : Int) * 1099511627776 * (2220584162431 : Int) = (21560906879 : Int) * 1099511627776 * (2220584162431 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P01LogDown - (1 : Rat)) / (q11EdgeS003G006082P01LogDown + (1 : Rat))) = N3.frac (21560906879) (2220584162431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P01LogDown = ((q11EdgeS003G006082P01LogDown - (1 : Rat)) / (q11EdgeS003G006082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P01LogDown = N3.frac (21560906879) (2220584162431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt23 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21560906879 : Int) * 2220584162431 = (21560906879 : Int) * 2220584162431 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P01LogDown = q11EdgeS003G006082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P01LogH0 : Rat := ((10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388 : Rat) / 10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465)
def q11EdgeS003G006082P01LogH1 : Rat := ((682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003 : Rat) / 2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065)
def q11EdgeS003G006082P01LogH2 : Rat := ((83093281285371051235218078153422799573617077143354788823705994915938581669728 : Rat) / 415438428853101236226599287272648038060232467114109681126088597512235460950665)
def q11EdgeS003G006082P01LogH3 : Rat := ((2407332022407624563655623668674786998050898289554159 : Rat) / 16850088520187737059575693567431469597359900884764853)
def q11EdgeS003G006082P01LogH4 : Rat := ((54245118101182247895813140 : Rat) / 488168408221499193391146339)
def q11EdgeS003G006082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P01LogP1 : Rat := ((464872705444909520641 : Rat) / 4930994022439385791829761)
def q11EdgeS003G006082P01LogP2 : Rat := ((216106632267669609879214489367004405050881 : Rat) / 24314702049332953909921635739439350068340405317121)
def q11EdgeS003G006082P01LogP3 : Rat := ((100462074806859753760394911880757871896814234476427864924734721 : Rat) / 119895650462655479430475984782871006655189745198877252850242019484050638081)
def q11EdgeS003G006082P01LogP4 : Rat := ((46702076510073779831148960258297146774438934600960186780868948156369127264198876161 : Rat) / 591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641)
def q11EdgeS003G006082P01LogP5 : Rat := ((21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201 : Rat) / 2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801)
def q11EdgeS003G006082P01LogP6 : Rat := ((10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841 : Rat) / 14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561)
theorem q11EdgeS003G006082P01LogH6_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 6 0 = q11EdgeS003G006082P01LogH6 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P01LogH5_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 5 1 = q11EdgeS003G006082P01LogH5 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (464872705444909520641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4930994022439385791829761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH6)) = q11EdgeS003G006082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 5 0 q11EdgeS003G006082P01LogH6 q11EdgeS003G006082P01LogH5 q11EdgeS003G006082P01LogH6_exact hBridge32
theorem q11EdgeS003G006082P01LogH4_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 4 2 = q11EdgeS003G006082P01LogH4 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH4 = N3.frac (54245118101182247895813140) (488168408221499193391146339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54240934246833243710127371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (464872705444909520641 : Int) * (1 : Int) * (54240934246833243710127371 : Int) = (464872705444909520641 : Int) * 4930994022439385791829761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH5) = N3.frac (464872705444909520641) (54240934246833243710127371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54240934246833243710127371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488168408221499193391146339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54240934246833243710127371 + (464872705444909520641 : Int) * 9) * (488168408221499193391146339 : Int) = (54245118101182247895813140 : Int) * 9 * 54240934246833243710127371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH5)) = N3.frac (54245118101182247895813140) (488168408221499193391146339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488168408221499193391146339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488168408221499193391146339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54245118101182247895813140 : Int) * 488168408221499193391146339 = (54245118101182247895813140 : Int) * 488168408221499193391146339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH5)) = q11EdgeS003G006082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 4 1 q11EdgeS003G006082P01LogH5 q11EdgeS003G006082P01LogH4 q11EdgeS003G006082P01LogH5_exact hBridge32
theorem q11EdgeS003G006082P01LogH3_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 3 3 = q11EdgeS003G006082P01LogH3 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH3 = N3.frac (2407332022407624563655623668674786998050898289554159) (16850088520187737059575693567431469597359900884764853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P01LogH4 = N3.frac (54245118101182247895813140) (488168408221499193391146339) := rfl
  have hInt19 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488168408221499193391146339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2407155502883962437082241938204495656765700126394979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (464872705444909520641 : Int) * (54245118101182247895813140 : Int) * (2407155502883962437082241938204495656765700126394979 : Int) = (25217074808875224768818638613048755028309022740 : Int) * 4930994022439385791829761 * 488168408221499193391146339 := rfl
  have hBridge23 : ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH4) = N3.frac (25217074808875224768818638613048755028309022740) (2407155502883962437082241938204495656765700126394979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2407155502883962437082241938204495656765700126394979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16850088520187737059575693567431469597359900884764853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2407155502883962437082241938204495656765700126394979 + (25217074808875224768818638613048755028309022740 : Int) * 7) * (16850088520187737059575693567431469597359900884764853 : Int) = (2407332022407624563655623668674786998050898289554159 : Int) * 7 * 2407155502883962437082241938204495656765700126394979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH4)) = N3.frac (2407332022407624563655623668674786998050898289554159) (16850088520187737059575693567431469597359900884764853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16850088520187737059575693567431469597359900884764853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16850088520187737059575693567431469597359900884764853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2407332022407624563655623668674786998050898289554159 : Int) * 16850088520187737059575693567431469597359900884764853 = (2407332022407624563655623668674786998050898289554159 : Int) * 16850088520187737059575693567431469597359900884764853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH4)) = q11EdgeS003G006082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 3 2 q11EdgeS003G006082P01LogH4 q11EdgeS003G006082P01LogH3 q11EdgeS003G006082P01LogH4_exact hBridge32
theorem q11EdgeS003G006082P01LogH2_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 2 4 = q11EdgeS003G006082P01LogH2 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH2 = N3.frac (83093281285371051235218078153422799573617077143354788823705994915938581669728) (415438428853101236226599287272648038060232467114109681126088597512235460950665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P01LogH3 = N3.frac (2407332022407624563655623668674786998050898289554159) (16850088520187737059575693567431469597359900884764853) := rfl
  have hInt19 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16850088520187737059575693567431469597359900884764853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83087685770620247245319857454529607612046493422821936225217719502447092190133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (464872705444909520641 : Int) * (2407332022407624563655623668674786998050898289554159 : Int) * (83087685770620247245319857454529607612046493422821936225217719502447092190133 : Int) = (1119102950160797979644139778638392314116744106570519697655082698297895919 : Int) * 4930994022439385791829761 * 16850088520187737059575693567431469597359900884764853 := rfl
  have hBridge23 : ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH3) = N3.frac (1119102950160797979644139778638392314116744106570519697655082698297895919) (83087685770620247245319857454529607612046493422821936225217719502447092190133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83087685770620247245319857454529607612046493422821936225217719502447092190133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (415438428853101236226599287272648038060232467114109681126088597512235460950665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83087685770620247245319857454529607612046493422821936225217719502447092190133 + (1119102950160797979644139778638392314116744106570519697655082698297895919 : Int) * 5) * (415438428853101236226599287272648038060232467114109681126088597512235460950665 : Int) = (83093281285371051235218078153422799573617077143354788823705994915938581669728 : Int) * 5 * 83087685770620247245319857454529607612046493422821936225217719502447092190133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH3)) = N3.frac (83093281285371051235218078153422799573617077143354788823705994915938581669728) (415438428853101236226599287272648038060232467114109681126088597512235460950665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415438428853101236226599287272648038060232467114109681126088597512235460950665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (415438428853101236226599287272648038060232467114109681126088597512235460950665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83093281285371051235218078153422799573617077143354788823705994915938581669728 : Int) * 415438428853101236226599287272648038060232467114109681126088597512235460950665 = (83093281285371051235218078153422799573617077143354788823705994915938581669728 : Int) * 415438428853101236226599287272648038060232467114109681126088597512235460950665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH3)) = q11EdgeS003G006082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 2 3 q11EdgeS003G006082P01LogH3 q11EdgeS003G006082P01LogH2 q11EdgeS003G006082P01LogH3_exact hBridge32
theorem q11EdgeS003G006082P01LogH1_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 1 5 = q11EdgeS003G006082P01LogH1 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH1 = N3.frac (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003) (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P01LogH2 = N3.frac (83093281285371051235218078153422799573617077143354788823705994915938581669728) (415438428853101236226599287272648038060232467114109681126088597512235460950665) := rfl
  have hInt19 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (415438428853101236226599287272648038060232467114109681126088597512235460950665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (464872705444909520641 : Int) * (83093281285371051235218078153422799573617077143354788823705994915938581669728 : Int) * (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) = (38627798475425309461571629986962187934796829497523206437521470715435434529838089435516113860855648 : Int) * 4930994022439385791829761 * 415438428853101236226599287272648038060232467114109681126088597512235460950665 := rfl
  have hBridge23 : ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH2) = N3.frac (38627798475425309461571629986962187934796829497523206437521470715435434529838089435516113860855648) (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 + (38627798475425309461571629986962187934796829497523206437521470715435434529838089435516113860855648 : Int) * 3) * (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) = (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003 : Int) * 3 * 2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH2)) = N3.frac (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003) (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003 : Int) * 2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 = (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003 : Int) * 2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH2)) = q11EdgeS003G006082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 1 4 q11EdgeS003G006082P01LogH2 q11EdgeS003G006082P01LogH1 q11EdgeS003G006082P01LogH2_exact hBridge32
theorem q11EdgeS003G006082P01LogH0_exact : hsum (q11EdgeS003G006082P01LogY ^ 2) 0 6 = q11EdgeS003G006082P01LogH0 := by
  have hBridge1 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt2 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge6 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge8 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P01LogH0 = N3.frac (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388) (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P01LogH1 = N3.frac (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003) (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065) := rfl
  have hInt19 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (464872705444909520641 : Int) * (682880097587226176980229117822309788099929034610937352006697596211586136127530559047114703218827436003 : Int) * (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) = (317452318459857663212419940606941626286664978266566782407760724884859506394047121389175427599339065446160492393193835037923 : Int) * 4930994022439385791829761 * 2048524409366252255012302638576968477735982713344319486400780224222612102079002162873037561314899741065 := rfl
  have hBridge23 : ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH1) = N3.frac (317452318459857663212419940606941626286664978266566782407760724884859506394047121389175427599339065446160492393193835037923) (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 + (317452318459857663212419940606941626286664978266566782407760724884859506394047121389175427599339065446160492393193835037923 : Int) * 1) * (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) = (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388 : Int) * 1 * 10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH1)) = N3.frac (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388) (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388 : Int) * 10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 = (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388 : Int) * 10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P01LogY ^ 2) * q11EdgeS003G006082P01LogH1)) = q11EdgeS003G006082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 0 5 q11EdgeS003G006082P01LogH1 q11EdgeS003G006082P01LogH0 q11EdgeS003G006082P01LogH1_exact hBridge32
theorem q11EdgeS003G006082P01LogP0_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P01LogP0 := by
  have hBridge1 : q11EdgeS003G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P01LogP1_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P01LogP1 := by
  have hBridge1 : q11EdgeS003G006082P01LogP1 = N3.frac (464872705444909520641) (4930994022439385791829761) := rfl
  have hBridge2 : q11EdgeS003G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt4 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge8 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge10 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (464872705444909520641 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 1 * 4930994022439385791829761 := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogP0 * (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464872705444909520641 : Int) * 4930994022439385791829761 = (464872705444909520641 : Int) * 4930994022439385791829761 := rfl
  have hBridge19 : (q11EdgeS003G006082P01LogP0 * (q11EdgeS003G006082P01LogY ^ 2)) = q11EdgeS003G006082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 0 q11EdgeS003G006082P01LogP0 q11EdgeS003G006082P01LogP1 q11EdgeS003G006082P01LogP0_exact hBridge19
theorem q11EdgeS003G006082P01LogP2_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P01LogP2 := by
  have hBridge1 : q11EdgeS003G006082P01LogP2 = N3.frac (216106632267669609879214489367004405050881) (24314702049332953909921635739439350068340405317121) := rfl
  have hBridge2 : q11EdgeS003G006082P01LogP1 = N3.frac (464872705444909520641) (4930994022439385791829761) := rfl
  have hBridge3 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt4 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge8 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge10 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge9.trans hBridge8
  have hInt11 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24314702049332953909921635739439350068340405317121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464872705444909520641 : Int) * (464872705444909520641 : Int) * (24314702049332953909921635739439350068340405317121 : Int) = (216106632267669609879214489367004405050881 : Int) * 4930994022439385791829761 * 4930994022439385791829761 := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogP1 * (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (216106632267669609879214489367004405050881) (24314702049332953909921635739439350068340405317121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24314702049332953909921635739439350068340405317121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24314702049332953909921635739439350068340405317121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216106632267669609879214489367004405050881 : Int) * 24314702049332953909921635739439350068340405317121 = (216106632267669609879214489367004405050881 : Int) * 24314702049332953909921635739439350068340405317121 := rfl
  have hBridge19 : (q11EdgeS003G006082P01LogP1 * (q11EdgeS003G006082P01LogY ^ 2)) = q11EdgeS003G006082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 1 q11EdgeS003G006082P01LogP1 q11EdgeS003G006082P01LogP2 q11EdgeS003G006082P01LogP1_exact hBridge19
theorem q11EdgeS003G006082P01LogP3_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P01LogP3 := by
  have hBridge1 : q11EdgeS003G006082P01LogP3 = N3.frac (100462074806859753760394911880757871896814234476427864924734721) (119895650462655479430475984782871006655189745198877252850242019484050638081) := rfl
  have hBridge2 : q11EdgeS003G006082P01LogP2 = N3.frac (216106632267669609879214489367004405050881) (24314702049332953909921635739439350068340405317121) := rfl
  have hBridge3 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt4 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge8 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge10 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge9.trans hBridge8
  have hInt11 : (24314702049332953909921635739439350068340405317121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119895650462655479430475984782871006655189745198877252850242019484050638081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216106632267669609879214489367004405050881 : Int) * (464872705444909520641 : Int) * (119895650462655479430475984782871006655189745198877252850242019484050638081 : Int) = (100462074806859753760394911880757871896814234476427864924734721 : Int) * 24314702049332953909921635739439350068340405317121 * 4930994022439385791829761 := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogP2 * (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (100462074806859753760394911880757871896814234476427864924734721) (119895650462655479430475984782871006655189745198877252850242019484050638081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119895650462655479430475984782871006655189745198877252850242019484050638081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119895650462655479430475984782871006655189745198877252850242019484050638081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100462074806859753760394911880757871896814234476427864924734721 : Int) * 119895650462655479430475984782871006655189745198877252850242019484050638081 = (100462074806859753760394911880757871896814234476427864924734721 : Int) * 119895650462655479430475984782871006655189745198877252850242019484050638081 := rfl
  have hBridge19 : (q11EdgeS003G006082P01LogP2 * (q11EdgeS003G006082P01LogY ^ 2)) = q11EdgeS003G006082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 2 q11EdgeS003G006082P01LogP2 q11EdgeS003G006082P01LogP3 q11EdgeS003G006082P01LogP2_exact hBridge19
theorem q11EdgeS003G006082P01LogP4_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P01LogP4 := by
  have hBridge1 : q11EdgeS003G006082P01LogP4 = N3.frac (46702076510073779831148960258297146774438934600960186780868948156369127264198876161) (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641) := rfl
  have hBridge2 : q11EdgeS003G006082P01LogP3 = N3.frac (100462074806859753760394911880757871896814234476427864924734721) (119895650462655479430475984782871006655189745198877252850242019484050638081) := rfl
  have hBridge3 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt4 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge8 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge10 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge9.trans hBridge8
  have hInt11 : (119895650462655479430475984782871006655189745198877252850242019484050638081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100462074806859753760394911880757871896814234476427864924734721 : Int) * (464872705444909520641 : Int) * (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 : Int) = (46702076510073779831148960258297146774438934600960186780868948156369127264198876161 : Int) * 119895650462655479430475984782871006655189745198877252850242019484050638081 * 4930994022439385791829761 := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogP3 * (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (46702076510073779831148960258297146774438934600960186780868948156369127264198876161) (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46702076510073779831148960258297146774438934600960186780868948156369127264198876161 : Int) * 591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 = (46702076510073779831148960258297146774438934600960186780868948156369127264198876161 : Int) * 591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 := rfl
  have hBridge19 : (q11EdgeS003G006082P01LogP3 * (q11EdgeS003G006082P01LogY ^ 2)) = q11EdgeS003G006082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 3 q11EdgeS003G006082P01LogP3 q11EdgeS003G006082P01LogP4 q11EdgeS003G006082P01LogP3_exact hBridge19
theorem q11EdgeS003G006082P01LogP5_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P01LogP5 := by
  have hBridge1 : q11EdgeS003G006082P01LogP5 = N3.frac (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201) (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801) := rfl
  have hBridge2 : q11EdgeS003G006082P01LogP4 = N3.frac (46702076510073779831148960258297146774438934600960186780868948156369127264198876161) (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641) := rfl
  have hBridge3 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt4 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge8 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge10 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge9.trans hBridge8
  have hInt11 : (591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46702076510073779831148960258297146774438934600960186780868948156369127264198876161 : Int) * (464872705444909520641 : Int) * (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 : Int) = (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201 : Int) * 591204735747836148632699174192487295161899772970943574718839891550537403197403221608380248575728641 * 4930994022439385791829761 := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogP4 * (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201) (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201 : Int) * 2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 = (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201 : Int) * 2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 := rfl
  have hBridge19 : (q11EdgeS003G006082P01LogP4 * (q11EdgeS003G006082P01LogY ^ 2)) = q11EdgeS003G006082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 4 q11EdgeS003G006082P01LogP4 q11EdgeS003G006082P01LogP5 q11EdgeS003G006082P01LogP4_exact hBridge19
theorem q11EdgeS003G006082P01LogP6_exact : (q11EdgeS003G006082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P01LogP6 := by
  have hBridge1 : q11EdgeS003G006082P01LogP6 = N3.frac (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841) (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561) := rfl
  have hBridge2 : q11EdgeS003G006082P01LogP5 = N3.frac (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201) (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801) := rfl
  have hBridge3 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hInt4 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge8 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge10 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge9.trans hBridge8
  have hInt11 : (2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21710520657133156252716892005431551143599995499620103371167735498958307803489450341090331258681432339201 : Int) * (464872705444909520641 : Int) * (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 : Int) = (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841 : Int) * 2915227018010436709293410697111723895397507218602174201968301416125176425907365372306306640716618885379398457765585203884801 * 4930994022439385791829761 := rfl
  have hBridge15 : (q11EdgeS003G006082P01LogP5 * (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841) (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841 : Int) * 14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 = (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841 : Int) * 14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 := rfl
  have hBridge19 : (q11EdgeS003G006082P01LogP5 * (q11EdgeS003G006082P01LogY ^ 2)) = q11EdgeS003G006082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01LogY ^ 2) 5 q11EdgeS003G006082P01LogP5 q11EdgeS003G006082P01LogP6 q11EdgeS003G006082P01LogP5_exact hBridge19
def q11EdgeS003G006082P01LogPositive : QI := ⟨((1545599000433 : Rat) / 1099511627776), ((1545599000435 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P01LogPositive_exact : logPos q11EdgeS003G006082P01LogArgument q11EdgeS003G006082P01LogK = q11EdgeS003G006082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P01LogArgument q11EdgeS003G006082P01LogK q11EdgeS003G006082P01LogDown q11EdgeS003G006082P01LogUp q11EdgeS003G006082P01LogY q11EdgeS003G006082P01LogH0 q11EdgeS003G006082P01LogP6 q11EdgeS003G006082P01LogPositive
    q11EdgeS003G006082P01LogDown_exact q11EdgeS003G006082P01LogUp_exact q11EdgeS003G006082P01LogY_exact q11EdgeS003G006082P01LogH0_exact q11EdgeS003G006082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01LogDown = N3.frac (1121072534655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P01LogUp = N3.frac (8758379177) (8589934592) := rfl
  have hBridge6 : q11EdgeS003G006082P01LogY = N3.frac (21560906879) (2220584162431) := rfl
  have hBridge7 : q11EdgeS003G006082P01LogH0 = N3.frac (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388) (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465) := rfl
  have hBridge8 : q11EdgeS003G006082P01LogP6 = N3.frac (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841) (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1121072534655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121072534654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2220584162431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2220584162430 rfl
  have hInt15 : (0 : Int) * 2220584162431 ≤ (21560906879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21560906879 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G006082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21560906879 : Int) * (10101579069724623055364880485432730239178649177434800176602572167598621175275415062162741685510683776905061816650145925295873388 : Int) * (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) = (217799205653188045870098649513379412705658252359681674701700813097471052208910761333364869824627356473466048652532368017065616641642236052 : Int) * 2220584162431 * 10101261617406163197701668065492123297552362512456533609820164406873736315769021015041352510083084437839615656157752731460835465 := rfl
  have hBridge21 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0) = N3.frac (217799205653188045870098649513379412705658252359681674701700813097471052208910761333364869824627356473466048652532368017065616641642236052) (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (217799205653188045870098649513379412705658252359681674701700813097471052208910761333364869824627356473466048652532368017065616641642236052 : Int) * (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) = (435598411306376091740197299026758825411316504719363349403401626194942104417821522666729739649254712946932097305064736034131233283284472104 : Int) * 1 * 22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) = N3.frac (435598411306376091740197299026758825411316504719363349403401626194942104417821522666729739649254712946932097305064736034131233283284472104) (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31920824055364620053043017646242839784440546720152812839659609386901417425705229552095853595788504510602603431517695319554651837346743052867623602603847972145791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21560906879 : Int) * (10092628474499085230819806051461464148491089933532373279320101698598378532077768898720855919924365410378700640466192222947841 : Int) * (31920824055364620053043017646242839784440546720152812839659609386901417425705229552095853595788504510602603431517695319554651837346743052867623602603847972145791 : Int) = (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * 2220584162431 * 14374966999863259078807188656908443478897967381228124285950972129673573902494545126869505541446686956168194697503747847108411698760471304623247362561 := rfl
  have hBridge31 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) = N3.frac (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239) (31920824055364620053043017646242839784440546720152812839659609386901417425705229552095853595788504510602603431517695319554651837346743052867623602603847972145791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2220584162431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21560906879 : Int) * (21560906879 : Int) * (4930994022439385791829761 : Int) = (464872705444909520641 : Int) * 2220584162431 * 2220584162431 := rfl
  have hBridge36 : (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) = N3.frac (464872705444909520641) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G006082P01LogY ^ 2) = (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogY) := pow_two q11EdgeS003G006082P01LogY
  have hBridge38 : (q11EdgeS003G006082P01LogY ^ 2) = N3.frac (464872705444909520641) (4930994022439385791829761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4930994022439385791829761 - (464872705444909520641 : Int) * 1) * (4930994022439385791829761 : Int) = (4930529149733940882309120 : Int) * 1 * 4930994022439385791829761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2)) = N3.frac (4930529149733940882309120) (4930994022439385791829761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31920824055364620053043017646242839784440546720152812839659609386901417425705229552095853595788504510602603431517695319554651837346743052867623602603847972145791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4930994022439385791829761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31917814698676877138832858983294984327803159789665455137616624847588691909632524009368353748811740730923343215883697453567842694290133418275484809676563645726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4930529149733940882309120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * 4930994022439385791829761 * (31917814698676877138832858983294984327803159789665455137616624847588691909632524009368353748811740730923343215883697453567842694290133418275484809676563645726720 : Int) = (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * 31920824055364620053043017646242839784440546720152812839659609386901417425705229552095853595788504510602603431517695319554651837346743052867623602603847972145791 * (4930529149733940882309120 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))) = N3.frac (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239) (31917814698676877138832858983294984327803159789665455137616624847588691909632524009368353748811740730923343215883697453567842694290133418275484809676563645726720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31917814698676877138832858983294984327803159789665455137616624847588691909632524009368353748811740730923343215883697453567842694290133418275484809676563645726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * (15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 : Int) = (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * 1 * 31917814698676877138832858983294984327803159789665455137616624847588691909632524009368353748811740730923343215883697453567842694290133418275484809676563645726720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2)))) = N3.frac (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239) (15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G006082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G006082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G006082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G006082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((8758379177 : Int) * 1099511627776 - (1121072534655 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G006082P01LogUp - q11EdgeS003G006082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1121072534655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1121072534655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1121072534655 : Int) = (1 : Int) * 1099511627776 * (1121072534655 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G006082P01LogUp - q11EdgeS003G006082P01LogDown) / q11EdgeS003G006082P01LogDown) = N3.frac (1) (1121072534655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((435598411306376091740197299026758825411316504719363349403401626194942104417821522666729739649254712946932097305064736034131233283284472104 : Int) * 15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 - (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * 22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415) * (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 : Int) = (71591022150796065740279734391664022858167573850644160060689850729187690887453588360760782298092535181903242021617594752510488969435154015114665915435493110466407 : Int) * 22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 * 15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) = N3.frac (71591022150796065740279734391664022858167573850644160060689850729187690887453588360760782298092535181903242021617594752510488969435154015114665915435493110466407) (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G006082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((71591022150796065740279734391664022858167573850644160060689850729187690887453588360760782298092535181903242021617594752510488969435154015114665915435493110466407 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160) * (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 : Int) = (494210788446810722864051049172294414110450644510011219011071954023278114876726924163520484358498985619405758437100190416975780708409293649478433134707057423198456186609073243319 : Int) * 3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogK : Rat) * L2.lo)) = N3.frac (494210788446810722864051049172294414110450644510011219011071954023278114876726924163520484358498985619405758437100190416975780708409293649478433134707057423198456186609073243319) (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (737301519539435861907039042514114137972252991141272013678944033979298783112511304616408971597551210884329228286913411177417166238102081962163699103528620216287232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((435598411306376091740197299026758825411316504719363349403401626194942104417821522666729739649254712946932097305064736034131233283284472104 : Int) * 15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 + (217606222703018602832390059104401310362613418418105799807288569156289364350521489611402756704665123336343784634109229666692406675098239 : Int) * 22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415) * (737301519539435861907039042514114137972252991141272013678944033979298783112511304616408971597551210884329228286913411177417166238102081962163699103528620216287232 : Int) = (14318204430159213148055966985147782330552416482970293258819047651317400010466619865615946500755773024566288497938238461559494072052730994715754385465475401170565 : Int) * 22430701568184273275105655245422406666523094702088574490256110735972433655923499268342439216432265538621133414940017836798161784126525415415 * 15958907349338438569416429491647492163901579894832727568808312423794345954816262004684176874405870365461671607941848726783921347145066709137742404838281822863360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) = N3.frac (14318204430159213148055966985147782330552416482970293258819047651317400010466619865615946500755773024566288497938238461559494072052730994715754385465475401170565) (737301519539435861907039042514114137972252991141272013678944033979298783112511304616408971597551210884329228286913411177417166238102081962163699103528620216287232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (737301519539435861907039042514114137972252991141272013678944033979298783112511304616408971597551210884329228286913411177417166238102081962163699103528620216287232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1121072534655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14318204430159213148055966985147782330552416482970293258819047651317400010466619865615946500755773024566288497938238461559494072052730994715754385465475401170565 : Int) * 1121072534655 + (1 : Int) * 737301519539435861907039042514114137972252991141272013678944033979298783112511304616408971597551210884329228286913411177417166238102081962163699103528620216287232) * (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 : Int) = (71591022154084441366065430413930249473732410831733098542387292966548723487858427313051547621787550505263679589640097880546105646815711130276045564372974506195097 : Int) * 737301519539435861907039042514114137972252991141272013678944033979298783112511304616408971597551210884329228286913411177417166238102081962163699103528620216287232 * 1121072534655 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogUp - q11EdgeS003G006082P01LogDown) / q11EdgeS003G006082P01LogDown)) = N3.frac (71591022154084441366065430413930249473732410831733098542387292966548723487858427313051547621787550505263679589640097880546105646815711130276045564372974506195097) (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G006082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((71591022154084441366065430413930249473732410831733098542387292966548723487858427313051547621787550505263679589640097880546105646815711130276045564372974506195097 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160) * (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 : Int) = (494210788447124326802455009516385885328048150785782367679496557690420387133310546074768095705203480893904176032391138830527007225156738872994473108091771761057641118462871747401 : Int) * 3686507597697179309535195212570570689861264955706360068394720169896493915562556523082044857987756054421646141434567055887085831190510409810818495517643101081436160 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogUp - q11EdgeS003G006082P01LogDown) / q11EdgeS003G006082P01LogDown)) + ((q11EdgeS003G006082P01LogK : Rat) * L2.hi)) = N3.frac (494210788447124326802455009516385885328048150785782367679496557690420387133310546074768095705203480893904176032391138830527007225156738872994473108091771761057641118462871747401) (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1545599000433 : Int) * 351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 ≤ (494210788446810722864051049172294414110450644510011219011071954023278114876726924163520484358498985619405758437100190416975780708409293649478433134707057423198456186609073243319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86900462298454781210868715915595123670546703437117499354255423472186210684855434673826010833783448978704198310556516023992052272238956972198080094238297900759735532481406828544 rfl
  have hInt114 : (494210788446810722864051049172294414110450644510011219011071954023278114876726924163520484358498985619405758437100190416975780708409293649478433134707057423198456186609073243319 : Int) * 1099511627776 < ((1545599000433 : Int)+1) * 351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264672299017575655260612150761743542278441729991299712978920251910093558789417915382063582098703662534590607352987858049712269702564052996637607115619938515240264467518593171455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogK : Rat) * L2.lo))) = N3.frac (1545599000433) 1099511627776 := root129_rdn_cert (1545599000433 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1545599000435 : Int)-1) * 351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 < (494210788447124326802455009516385885328048150785782367679496557690420387133310546074768095705203480893904176032391138830527007225156738872994473108091771761057641118462871747401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80138877773927222116354431537543278993069492085531158608338403105529301508183439424803510421551409599959675149566026140565753094953212185073370780698508979941362004395007410175 rfl
  have hInt118 : (494210788447124326802455009516385885328048150785782367679496557690420387133310546074768095705203480893904176032391138830527007225156738872994473108091771761057641118462871747401 : Int) * 1099511627776 ≤ (1545599000435 : Int) * 351572761316030436471480866677338665948988433428417212333175675382279769474273350055889592932487111513294805663544374073704321974803009968835687209858236416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271433883542103214355126435139795386955918941342886053724837272276750467966089910631086082510935701913335130513978347933138568879849797783762316429159727436058637995604992589824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogUp - q11EdgeS003G006082P01LogDown) / q11EdgeS003G006082P01LogDown)) + ((q11EdgeS003G006082P01LogK : Rat) * L2.hi))) = N3.frac (1545599000435) 1099511627776 := root129_rup_cert (1545599000435 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G006082P01LogPositive.lo = N3.frac (1545599000433) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G006082P01LogPositive.hi = N3.frac (1545599000435) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1545599000433 : Int) * 1099511627776 = (1545599000433 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogK : Rat) * L2.lo))) = q11EdgeS003G006082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1545599000435 : Int) * 1099511627776 = (1545599000435 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P01LogY * q11EdgeS003G006082P01LogP6) / ((1 : Rat) - (q11EdgeS003G006082P01LogY ^ 2))))) + ((q11EdgeS003G006082P01LogUp - q11EdgeS003G006082P01LogDown) / q11EdgeS003G006082P01LogDown)) + ((q11EdgeS003G006082P01LogK : Rat) * L2.hi))) = q11EdgeS003G006082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G006082P01LogValue : QI := ⟨((1545599000433 : Rat) / 1099511627776), ((1545599000435 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P01LogValue_exact : logI q11EdgeS003G006082P01LogArgument = q11EdgeS003G006082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P01LogArgument q11EdgeS003G006082P01LogK q11EdgeS003G006082P01LogPositive q11EdgeS003G006082P01LogValue q11EdgeS003G006082P01LogK_exact q11EdgeS003G006082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01LogArgument = N3.frac (25975469276215118160049674585672250281185729) (6368974714670528995052291346568044006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6368974714670528995052291346568044006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6368974714670528995052291346568044006249999 rfl
  have hInt7 : (0 : Int) * 6368974714670528995052291346568044006250000 < (25975469276215118160049674585672250281185729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25975469276215118160049674585672250281185728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P01LogPositive.lo = N3.frac (1545599000433) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082P01LogPositive.hi = N3.frac (1545599000435) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082P01LogValue.lo = N3.frac (1545599000433) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082P01LogValue.hi = N3.frac (1545599000435) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1545599000433 : Int) * 1099511627776 = (1545599000433 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082P01LogPositive.lo = q11EdgeS003G006082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1545599000435 : Int) * 1099511627776 = (1545599000435 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082P01LogPositive.hi = q11EdgeS003G006082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P01AtanMagnitude : Rat := ((5066061810124616202527 : Rat) / 557213614525000000000)
def q11EdgeS003G006082P01AtanReduced : Rat := ((557213614525000000000 : Rat) / 5066061810124616202527)
def q11EdgeS003G006082P01AtanRatio : Rat := ((557213614525000000000 : Rat) / 5066061810124616202527)
def q11EdgeS003G006082P01AtanDown : Rat := ((120934736149 : Rat) / 1099511627776)
def q11EdgeS003G006082P01AtanUp : Rat := ((60467368075 : Rat) / 549755813888)
def q11EdgeS003G006082P01AtanIndex : Nat := 0
theorem q11EdgeS003G006082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P01AtanArgument = q11EdgeS003G006082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P01AtanArgument = N3.frac (5066061810124616202527) (557213614525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt5 : (0 : Int) * 557213614525000000000 ≤ (5066061810124616202527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5066061810124616202527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P01AtanMagnitude = N3.frac (5066061810124616202527) (557213614525000000000) := rfl
  have hInt8 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5066061810124616202527 : Int) * 557213614525000000000 = (5066061810124616202527 : Int) * 557213614525000000000 := rfl
  have hBridge11 : q11EdgeS003G006082P01AtanArgument = q11EdgeS003G006082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P01AtanMagnitude = q11EdgeS003G006082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P01AtanMagnitude = N3.frac (5066061810124616202527) (557213614525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt5 : (1 : Int) * 557213614525000000000 < (5066061810124616202527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4508848195599616202526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 557213614525000000000 * (5066061810124616202527 : Int) = (557213614525000000000 : Int) * 1 * (5066061810124616202527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P01AtanMagnitude) = N3.frac (557213614525000000000) (5066061810124616202527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P01AtanReduced = N3.frac (557213614525000000000) (5066061810124616202527) := rfl
  have hInt14 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (557213614525000000000 : Int) * 5066061810124616202527 = (557213614525000000000 : Int) * 5066061810124616202527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P01AtanMagnitude) = q11EdgeS003G006082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P01AtanIndex_exact : atIdx q11EdgeS003G006082P01AtanReduced = q11EdgeS003G006082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P01AtanReduced = N3.frac (557213614525000000000) (5066061810124616202527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5066061810124616202527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5066061810124616202526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (557213614525000000000 : Int) * 8 < (1 : Int) * 5066061810124616202527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608352893924616202526 rfl
  have hBridge13 : q11EdgeS003G006082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082P01AtanIndex]
theorem q11EdgeS003G006082P01AtanRatio_exact : (q11EdgeS003G006082P01AtanReduced - (q11EdgeS003G006082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P01AtanReduced * ((q11EdgeS003G006082P01AtanIndex : Rat) / 4)) = q11EdgeS003G006082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P01AtanReduced = N3.frac (557213614525000000000) (5066061810124616202527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((557213614525000000000 : Int) * 1 - (0 : Int) * 5066061810124616202527) * (5066061810124616202527 : Int) = (557213614525000000000 : Int) * 5066061810124616202527 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082P01AtanReduced - ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (557213614525000000000) (5066061810124616202527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557213614525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5066061810124616202527 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082P01AtanReduced * ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P01AtanReduced * ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (557213614525000000000 : Int) * 1 * (5066061810124616202527 : Int) = (557213614525000000000 : Int) * 5066061810124616202527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P01AtanReduced - ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P01AtanReduced * ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (557213614525000000000) (5066061810124616202527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P01AtanRatio = N3.frac (557213614525000000000) (5066061810124616202527) := rfl
  have hInt35 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5066061810124616202527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (557213614525000000000 : Int) * 5066061810124616202527 = (557213614525000000000 : Int) * 5066061810124616202527 := rfl
  have hBridge38 : ((q11EdgeS003G006082P01AtanReduced - ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P01AtanReduced * ((q11EdgeS003G006082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P01AtanDown_exact : rdn q11EdgeS003G006082P01AtanRatio = q11EdgeS003G006082P01AtanDown := by
  have hBridge1 : q11EdgeS003G006082P01AtanRatio = N3.frac (557213614525000000000) (5066061810124616202527) := rfl
  have hInt2 : 0 < (5066061810124616202527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120934736149 : Int) * 5066061810124616202527 ≤ (557213614525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3385549783906907951477 rfl
  have hInt4 : (557213614525000000000 : Int) * 1099511627776 < ((120934736149 : Int)+1) * 5066061810124616202527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680512026217708251049 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P01AtanRatio) = N3.frac (120934736149) 1099511627776 := root129_rdn_cert (120934736149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120934736149 : Int) * 1099511627776 = (120934736149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P01AtanRatio) = q11EdgeS003G006082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P01AtanUp_exact : rup q11EdgeS003G006082P01AtanRatio = q11EdgeS003G006082P01AtanUp := by
  have hBridge1 : q11EdgeS003G006082P01AtanRatio = N3.frac (557213614525000000000) (5066061810124616202527) := rfl
  have hInt2 : 0 < (5066061810124616202527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120934736150 : Int)-1) * 5066061810124616202527 < (557213614525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3385549783906907951476 rfl
  have hInt4 : (557213614525000000000 : Int) * 1099511627776 ≤ (120934736150 : Int) * 5066061810124616202527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1680512026217708251050 rfl
  have hBridge5 : (rup q11EdgeS003G006082P01AtanRatio) = N3.frac (120934736150) 1099511627776 := root129_rup_cert (120934736150 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P01AtanUp = N3.frac (60467368075) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120934736150 : Int) * 549755813888 = (60467368075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P01AtanRatio) = q11EdgeS003G006082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P01AtanH0 : Rat := ((8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G006082P01AtanH1 : Rat := ((2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G006082P01AtanH2 : Rat := ((1213943075203596929278761059466941497009847954971598911801799015583481750093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082P01AtanH3 : Rat := ((143340716417995048302685410646307350730061495713935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082P01AtanH4 : Rat := ((13166557122094066695616127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P01AtanP1 : Rat := ((14625210407428247350201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P01AtanP2 : Rat := ((213896779461547520855043073276568177934740401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P01AtanP3 : Rat := ((3128285405096409387355160899094741487134602876572024460431070170601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P01AtanP4 : Rat := ((45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P01AtanP5 : Rat := ((669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P01AtanP6 : Rat := ((9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P01AtanH6_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 6 0 = q11EdgeS003G006082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P01AtanH5_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 5 1 = q11EdgeS003G006082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14625210407428247350201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH6)) = q11EdgeS003G006082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P01AtanDown ^ 2) 5 0 q11EdgeS003G006082P01AtanH6 q11EdgeS003G006082P01AtanH5 q11EdgeS003G006082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a22ffd565c39fbe4 : q11EdgeS003G006082P01AtanH4 = N3.frac (13166557122094066695616127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanH4_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 4 2 = q11EdgeS003G006082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH4 = N3.frac (13166557122094066695616127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a22ffd565c39fbe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14625210407428247350201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14625210407428247350201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH5) = N3.frac (-14625210407428247350201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14625210407428247350201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166557122094066695616127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH5)) = N3.frac (13166557122094066695616127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166557122094066695616127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166557122094066695616127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH5)) = q11EdgeS003G006082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P01AtanDown ^ 2) 4 1 q11EdgeS003G006082P01AtanH5 q11EdgeS003G006082P01AtanH4 q11EdgeS003G006082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_234061ac82f86633 : q11EdgeS003G006082P01AtanH3 = N3.frac (143340716417995048302685410646307350730061495713935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanH3_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 3 3 = q11EdgeS003G006082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH3 = N3.frac (143340716417995048302685410646307350730061495713935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_234061ac82f86633
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P01AtanH4 = N3.frac (13166557122094066695616127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a22ffd565c39fbe4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14625210407428247350201 : Int) * (13166557122094066695616127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-192563668252048657068483970372095459410832291527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH4) = N3.frac (-192563668252048657068483970372095459410832291527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-192563668252048657068483970372095459410832291527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143340716417995048302685410646307350730061495713935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH4)) = N3.frac (143340716417995048302685410646307350730061495713935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143340716417995048302685410646307350730061495713935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143340716417995048302685410646307350730061495713935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH4)) = q11EdgeS003G006082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P01AtanDown ^ 2) 3 2 q11EdgeS003G006082P01AtanH4 q11EdgeS003G006082P01AtanH3 q11EdgeS003G006082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a578d746643a327 : q11EdgeS003G006082P01AtanH2 = N3.frac (1213943075203596929278761059466941497009847954971598911801799015583481750093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanH2_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 2 4 = q11EdgeS003G006082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH2 = N3.frac (1213943075203596929278761059466941497009847954971598911801799015583481750093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a578d746643a327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P01AtanH3 = N3.frac (143340716417995048302685410646307350730061495713935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_234061ac82f86633
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14625210407428247350201 : Int) * (143340716417995048302685410646307350730061495713935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2096388137564682224492821709580206891719677112641005235294816382460750935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH3) = N3.frac (-2096388137564682224492821709580206891719677112641005235294816382460750935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2096388137564682224492821709580206891719677112641005235294816382460750935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213943075203596929278761059466941497009847954971598911801799015583481750093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH3)) = N3.frac (1213943075203596929278761059466941497009847954971598911801799015583481750093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213943075203596929278761059466941497009847954971598911801799015583481750093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213943075203596929278761059466941497009847954971598911801799015583481750093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH3)) = q11EdgeS003G006082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P01AtanDown ^ 2) 2 3 q11EdgeS003G006082P01AtanH3 q11EdgeS003G006082P01AtanH2 q11EdgeS003G006082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42660a5ad434ceaf : q11EdgeS003G006082P01AtanH1 = N3.frac (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanH1_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 1 5 = q11EdgeS003G006082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH1 = N3.frac (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42660a5ad434ceaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P01AtanH2 = N3.frac (1213943075203596929278761059466941497009847954971598911801799015583481750093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a578d746643a327
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14625210407428247350201 : Int) * (1213943075203596929278761059466941497009847954971598911801799015583481750093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17754172897493097359171772904529948472313528774190651345832032082225188003683113183233969335318693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH2) = N3.frac (-17754172897493097359171772904529948472313528774190651345832032082225188003683113183233969335318693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17754172897493097359171772904529948472313528774190651345832032082225188003683113183233969335318693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH2)) = N3.frac (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH2)) = q11EdgeS003G006082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P01AtanDown ^ 2) 1 4 q11EdgeS003G006082P01AtanH2 q11EdgeS003G006082P01AtanH1 q11EdgeS003G006082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce0e6ac7e42224a1 : q11EdgeS003G006082P01AtanH0 = N3.frac (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanH0_exact : hsum (-q11EdgeS003G006082P01AtanDown ^ 2) 0 6 = q11EdgeS003G006082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge8 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (-14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P01AtanH0 = N3.frac (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0e6ac7e42224a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P01AtanH1 = N3.frac (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42660a5ad434ceaf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14625210407428247350201 : Int) * (2449310853591158047807078297721302743893810194547743297943001024952438595272956722093287241076426587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35821686586968368886838847947073818635444290236644584688181191647874518666484216568098157783582273017484432477808656193987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH1) = N3.frac (-35821686586968368886838847947073818635444290236644584688181191647874518666484216568098157783582273017484432477808656193987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35821686586968368886838847947073818635444290236644584688181191647874518666484216568098157783582273017484432477808656193987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH1)) = N3.frac (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P01AtanDown ^ 2)) * q11EdgeS003G006082P01AtanH1)) = q11EdgeS003G006082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P01AtanDown ^ 2) 0 5 q11EdgeS003G006082P01AtanH1 q11EdgeS003G006082P01AtanH0 q11EdgeS003G006082P01AtanH1_exact hBridge33
theorem q11EdgeS003G006082P01AtanP0_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5de689a7de2ecf8f : q11EdgeS003G006082P01AtanP1 = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanP1_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP1 = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5de689a7de2ecf8f
  have hBridge2 : q11EdgeS003G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge10 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14625210407428247350201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01AtanP0 * (q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14625210407428247350201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14625210407428247350201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P01AtanP0 * (q11EdgeS003G006082P01AtanDown ^ 2)) = q11EdgeS003G006082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01AtanDown ^ 2) 0 q11EdgeS003G006082P01AtanP0 q11EdgeS003G006082P01AtanP1 q11EdgeS003G006082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5678e3330d6e89c4 : q11EdgeS003G006082P01AtanP2 = N3.frac (213896779461547520855043073276568177934740401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanP2_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP2 = N3.frac (213896779461547520855043073276568177934740401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5678e3330d6e89c4
  have hBridge2 : q11EdgeS003G006082P01AtanP1 = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5de689a7de2ecf8f
  have hBridge3 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge10 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14625210407428247350201 : Int) * (14625210407428247350201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (213896779461547520855043073276568177934740401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01AtanP1 * (q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (213896779461547520855043073276568177934740401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213896779461547520855043073276568177934740401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (213896779461547520855043073276568177934740401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P01AtanP1 * (q11EdgeS003G006082P01AtanDown ^ 2)) = q11EdgeS003G006082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01AtanDown ^ 2) 1 q11EdgeS003G006082P01AtanP1 q11EdgeS003G006082P01AtanP2 q11EdgeS003G006082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b3afa2b1433384d : q11EdgeS003G006082P01AtanP3 = N3.frac (3128285405096409387355160899094741487134602876572024460431070170601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanP3_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP3 = N3.frac (3128285405096409387355160899094741487134602876572024460431070170601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b3afa2b1433384d
  have hBridge2 : q11EdgeS003G006082P01AtanP2 = N3.frac (213896779461547520855043073276568177934740401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5678e3330d6e89c4
  have hBridge3 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge10 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213896779461547520855043073276568177934740401 : Int) * (14625210407428247350201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3128285405096409387355160899094741487134602876572024460431070170601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01AtanP2 * (q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (3128285405096409387355160899094741487134602876572024460431070170601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3128285405096409387355160899094741487134602876572024460431070170601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3128285405096409387355160899094741487134602876572024460431070170601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P01AtanP2 * (q11EdgeS003G006082P01AtanDown ^ 2)) = q11EdgeS003G006082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01AtanDown ^ 2) 2 q11EdgeS003G006082P01AtanP2 q11EdgeS003G006082P01AtanP3 q11EdgeS003G006082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea802336423825e5 : q11EdgeS003G006082P01AtanP4 = N3.frac (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanP4_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP4 = N3.frac (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea802336423825e5
  have hBridge2 : q11EdgeS003G006082P01AtanP3 = N3.frac (3128285405096409387355160899094741487134602876572024460431070170601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b3afa2b1433384d
  have hBridge3 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge10 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3128285405096409387355160899094741487134602876572024460431070170601 : Int) * (14625210407428247350201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01AtanP3 * (q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P01AtanP3 * (q11EdgeS003G006082P01AtanDown ^ 2)) = q11EdgeS003G006082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01AtanDown ^ 2) 3 q11EdgeS003G006082P01AtanP3 q11EdgeS003G006082P01AtanP4 q11EdgeS003G006082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e5d7297c0b39bec : q11EdgeS003G006082P01AtanP5 = N3.frac (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanP5_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP5 = N3.frac (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e5d7297c0b39bec
  have hBridge2 : q11EdgeS003G006082P01AtanP4 = N3.frac (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea802336423825e5
  have hBridge3 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge10 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45751832264021897345684192567674239527334978381771804437863448902726773219377571261640801 : Int) * (14625210407428247350201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01AtanP4 * (q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P01AtanP4 * (q11EdgeS003G006082P01AtanDown ^ 2)) = q11EdgeS003G006082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01AtanDown ^ 2) 4 q11EdgeS003G006082P01AtanP4 q11EdgeS003G006082P01AtanP5 q11EdgeS003G006082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eeb52b2c3be203d2 : q11EdgeS003G006082P01AtanP6 = N3.frac (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanP6_exact : (q11EdgeS003G006082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P01AtanP6 = N3.frac (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eeb52b2c3be203d2
  have hBridge2 : q11EdgeS003G006082P01AtanP5 = N3.frac (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e5d7297c0b39bec
  have hBridge3 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120934736149 : Int) * (120934736149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14625210407428247350201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P01AtanDown ^ 2) = (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanDown) := pow_two q11EdgeS003G006082P01AtanDown
  have hBridge10 : (q11EdgeS003G006082P01AtanDown ^ 2) = N3.frac (14625210407428247350201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (669130173386684525669894125841471030491468998251157992563104691947041728712033450912830657640344728503717151001 : Int) * (14625210407428247350201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P01AtanP5 * (q11EdgeS003G006082P01AtanDown ^ 2)) = N3.frac (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P01AtanP5 * (q11EdgeS003G006082P01AtanDown ^ 2)) = q11EdgeS003G006082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P01AtanDown ^ 2) 5 q11EdgeS003G006082P01AtanP5 q11EdgeS003G006082P01AtanP6 q11EdgeS003G006082P01AtanP5_exact hBridge19
def q11EdgeS003G006082P01AtanSeries : QI := ⟨((16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Rat) / (45045 * 2 ^ 520)), ((16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082P01AtanShifted : QI := ⟨((16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Rat) / (45045 * 2 ^ 520)), ((16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082P01AtanPositive : QI := ⟨((4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G006082P01AtanValue : QI := ⟨((401664564369 : Rat) / 274877906944), ((803329128739 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4759c9134cb3c672 : q11EdgeS003G006082P01AtanSeries.lo = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d4c2d0b37649d93 : q11EdgeS003G006082P01AtanSeries.hi = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanSeries_exact : atser q11EdgeS003G006082P01AtanRatio = q11EdgeS003G006082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P01AtanRatio q11EdgeS003G006082P01AtanDown q11EdgeS003G006082P01AtanUp q11EdgeS003G006082P01AtanH0 q11EdgeS003G006082P01AtanP6 q11EdgeS003G006082P01AtanSeries
    q11EdgeS003G006082P01AtanDown_exact q11EdgeS003G006082P01AtanUp_exact q11EdgeS003G006082P01AtanH0_exact q11EdgeS003G006082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01AtanDown = N3.frac (120934736149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P01AtanUp = N3.frac (60467368075) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082P01AtanH0 = N3.frac (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0e6ac7e42224a1
  have hBridge7 : q11EdgeS003G006082P01AtanP6 = N3.frac (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eeb52b2c3be203d2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (120934736149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120934736149 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (120934736149 : Int) * (8911674140984169894270921083043362325916986281916614887270053478765469491621870522823622991332095312907920058407761408353853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1077730960885786813349443067901050340810577680480838351411249296363621627221400077755515528920997060701838906195927294973017856982532097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanH0) = N3.frac (1077730960885786813349443067901050340810577680480838351411249296363621627221400077755515528920997060701838906195927294973017856982532097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (120934736149 : Int) * (9786169575739206183745577554099712471164671926144577145872145658289355832226573336164157209886117320146867460258111292901975244701201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) = N3.frac (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) / (13 : Rat)) = N3.frac (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1077730960885786813349443067901050340810577680480838351411249296363621627221400077755515528920997060701838906195927294973017856982532097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanH0) - ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) / (13 : Rat))) = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1077730960885786813349443067901050340810577680480838351411249296363621627221400077755515528920997060701838906195927294973017856982532097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1183487835551392171465980634050665500937064370118442051963223419673719162265494957595411031928533612450020378235188432644177632738869453278414949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16937658207771952623171395850630121061360285561158086243223680437170904645298015137606028588220917514319493551943692512574642341060895493601867955596837741502221 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanH0) + ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) / (13 : Rat))) = N3.frac (16937658207771952623171395850630121061360285561158086243223680437170904645298015137606028588220917514319493551943692512574642341060895493601867955596837741502221) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60467368075 : Int) * 1099511627776 - (120934736149 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G006082P01AtanUp - q11EdgeS003G006082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16937658207771952623171395850630121061360285561158086243223680437170904645298015137606028588220917514319493551943692512574642341060895493601867955596837741502221 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanH0) + ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P01AtanUp - q11EdgeS003G006082P01AtanDown)) = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082P01AtanSeries.lo = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4759c9134cb3c672
  have hBridge52 : q11EdgeS003G006082P01AtanSeries.hi = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d4c2d0b37649d93
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanH0) - ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) / (13 : Rat))) = q11EdgeS003G006082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanH0) + ((q11EdgeS003G006082P01AtanDown * q11EdgeS003G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P01AtanUp - q11EdgeS003G006082P01AtanDown)) = q11EdgeS003G006082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3c2162d75cf2a21e : q11EdgeS003G006082P01AtanShifted.lo = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f85d3f952f6d20bd : q11EdgeS003G006082P01AtanShifted.hi = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanShifted_exact : atanS q11EdgeS003G006082P01AtanReduced = q11EdgeS003G006082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P01AtanReduced q11EdgeS003G006082P01AtanRatio q11EdgeS003G006082P01AtanIndex q11EdgeS003G006082P01AtanSeries q11EdgeS003G006082P01AtanShifted
    q11EdgeS003G006082P01AtanIndex_exact q11EdgeS003G006082P01AtanRatio_exact q11EdgeS003G006082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01AtanSeries.lo = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4759c9134cb3c672
  have hBridge5 : q11EdgeS003G006082P01AtanSeries.hi = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d4c2d0b37649d93
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082P01AtanSeries.lo) = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082P01AtanSeries.hi) = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082P01AtanShifted.lo = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c2162d75cf2a21e
  have hBridge17 : q11EdgeS003G006082P01AtanShifted.hi = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f85d3f952f6d20bd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082P01AtanSeries.lo) = q11EdgeS003G006082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082P01AtanSeries.hi) = q11EdgeS003G006082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_09149967ec9bad27 : q11EdgeS003G006082P01AtanPositive.lo = N3.frac (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa632eec7df86a9c : q11EdgeS003G006082P01AtanPositive.hi = N3.frac (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P01AtanPositive_exact : atanP q11EdgeS003G006082P01AtanMagnitude = q11EdgeS003G006082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P01AtanMagnitude q11EdgeS003G006082P01AtanReduced q11EdgeS003G006082P01AtanShifted q11EdgeS003G006082P01AtanPositive
    q11EdgeS003G006082P01AtanReduced_exact q11EdgeS003G006082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01AtanMagnitude = N3.frac (5066061810124616202527) (557213614525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt7 : (1 : Int) * 557213614525000000000 < (5066061810124616202527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4508848195599616202526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P01AtanShifted.lo = N3.frac (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c2162d75cf2a21e
  have hBridge24 : q11EdgeS003G006082P01AtanShifted.hi = N3.frac (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f85d3f952f6d20bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16937658207912571786620379720692705108576318737400531846560024062661355370544340007581164930579236702731988547784586916687006102389220947666341496408459582480141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P01AtanShifted.hi) = N3.frac (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16937658207763751052471024702881861815566314449236592387138759633750799506999676263811528708164781315868228814009413871353472485222671342606987590285618325905651 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P01AtanShifted.lo) = N3.frac (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P01AtanPositive.lo = N3.frac (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09149967ec9bad27
  have hBridge46 : q11EdgeS003G006082P01AtanPositive.hi = N3.frac (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa632eec7df86a9c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P01AtanShifted.hi) = q11EdgeS003G006082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P01AtanShifted.lo) = q11EdgeS003G006082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P01AtanValue_exact : atanI q11EdgeS003G006082P01AtanArgument = q11EdgeS003G006082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P01AtanArgument q11EdgeS003G006082P01AtanMagnitude q11EdgeS003G006082P01AtanPositive q11EdgeS003G006082P01AtanValue
    q11EdgeS003G006082P01AtanMagnitude_exact q11EdgeS003G006082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01AtanArgument = N3.frac (5066061810124616202527) (557213614525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt7 : (0 : Int) * 557213614525000000000 ≤ (5066061810124616202527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5066061810124616202527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P01AtanPositive.lo = N3.frac (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09149967ec9bad27
  have hBridge10 : q11EdgeS003G006082P01AtanPositive.hi = N3.frac (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa632eec7df86a9c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1606658257476 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 673471093400140413153649244772422291857659247816243831762850160094424530184313074679144643384882122214486590660958699730315643171019824423824015583921977280112748749737951232 rfl
  have hInt13 : (4309214403433024759327182308170951374343033803665434005300090186063181050875080818048020381385313684310778576797307227069015483778187169438736933739738881191670368803606936807 : Int) * 1099511627776 < ((1606658257476 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2275526505253493797541233353099561784374313571463953237082647033423382406996658231815193382791524932962747223069560168241888183251168326177919654921346861119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P01AtanPositive.lo) = N3.frac (1606658257476) 1099511627776 := root129_rdn_cert (1606658257476 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1606658257478 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 845470513586673695595085468221659911238710307201122694616440249062686970207161104981779741411244615541950893429001748397706087909166610712947472515012748985878453218101428223 rfl
  have hInt17 : (4309214403435863289580066544398221530813111386823936447719161740469307909471121501032699950708945427341963945932384915217626827124461025471777157929429649378732317441777812249 : Int) * 1099511627776 ≤ (1606658257478 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2103527085066960515099797129650324164993262512079074374229056944455119966973810201512558284765162439635282920301517119574497738513021539888796197990256089414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G006082P01AtanPositive.hi) = N3.frac (1606658257478) 1099511627776 := root129_rup_cert (1606658257478 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P01AtanValue.lo = N3.frac (401664564369) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G006082P01AtanValue.hi = N3.frac (803329128739) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606658257476 : Int) * 274877906944 = (401664564369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P01AtanPositive.lo) = q11EdgeS003G006082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606658257478 : Int) * 549755813888 = (803329128739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P01AtanPositive.hi) = q11EdgeS003G006082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P01 : EV := ⟨⟨((-37638049587 : Rat) / 137438953472), ((-75276099173 : Rat) / 274877906944)⟩, ⟨((1545599000433 : Rat) / 2199023255552), ((1545599000435 : Rat) / 2199023255552)⟩, ⟨((401664564369 : Rat) / 274877906944), ((803329128739 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G006082P01AtU_exact : edge q11EdgeS003G006082P01U q11EdgeS003G006082Y = q11EdgeS003G006082P01 := by
  refine q11Edge082_exact q11EdgeS003G006082P01U q11EdgeS003G006082Y q11EdgeS003G006082P01LogArgument q11EdgeS003G006082P01AtanArgument q11EdgeS003G006082P01LogValue q11EdgeS003G006082P01AtanValue q11EdgeS003G006082P01
    q11EdgeS003G006082P01LogArgument_exact q11EdgeS003G006082P01AtanArgument_exact q11EdgeS003G006082P01LogValue_exact q11EdgeS003G006082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P01U = N3.frac (5066061810124616202527) (2523682768231880802500) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (2523682768231880802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2523682768231880802499 rfl
  have hInt18 : (0 : Int) * 2523682768231880802500 ≤ (5066061810124616202527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5066061810124616202527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P01LogValue.lo = N3.frac (1545599000433) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082P01LogValue.hi = N3.frac (1545599000435) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1545599000433 : Int) * (2199023255552 : Int) = (1545599000433 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) = N3.frac (1545599000433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1545599000435 : Int) * (2199023255552 : Int) = (1545599000435 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) = N3.frac (1545599000435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P01AtanValue.lo = N3.frac (401664564369) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G006082P01AtanValue.hi = N3.frac (803329128739) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1545599000433 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-653424255119 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) - (1 : Rat)) = N3.frac (-653424255119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5066061810124616202527 : Int) * (-653424255119 : Int) * (5549637096977754005149560340480000 : Int) = (-3310287664667490154701963420485713 : Int) * 2523682768231880802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3310287664667490154701963420485713) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2167826991006935158261547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (401664564369 : Int) * (2167826991006935158261547008 : Int) = (699415511683312549561640625 : Int) * 1009473107292752321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.lo) = N3.frac (699415511683312549561640625) (2167826991006935158261547008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2167826991006935158261547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3310287664667490154701963420485713 : Int) * 2167826991006935158261547008 + (699415511683312549561640625 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (-1519783954758210027824163420485713 : Int) * 5549637096977754005149560340480000 * 2167826991006935158261547008 := rfl
  have hBridge57 : ((q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.lo)) = N3.frac (-1519783954758210027824163420485713) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1545599000435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-653424255117 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) - (1 : Rat)) = N3.frac (-653424255117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5066061810124616202527 : Int) * (-653424255117 : Int) * (5549637096977754005149560340480000 : Int) = (-3310287664657358031081714188080659 : Int) * 2523682768231880802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3310287664657358031081714188080659) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (803329128739 : Int) * (4335653982013870316523094016 : Int) = (1398831023368366391668671875 : Int) * 1009473107292752321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.hi) = N3.frac (1398831023368366391668671875) (4335653982013870316523094016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3310287664657358031081714188080659 : Int) * 4335653982013870316523094016 + (1398831023368366391668671875 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (-1519783954745849049745814188080659 : Int) * 5549637096977754005149560340480000 * 4335653982013870316523094016 := rfl
  have hBridge77 : ((q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.hi)) = N3.frac (-1519783954745849049745814188080659) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-301104396696 : Int) * 5549637096977754005149560340480000 ≤ (-1519783954758210027824163420485713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3181216460623869606196501872115712 rfl
  have hInt80 : (-1519783954758210027824163420485713 : Int) * 1099511627776 < ((-301104396696 : Int)+1) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368420636353884398953058468364287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.lo))) = N3.frac (-301104396696) 1099511627776 := root129_rdn_cert (-301104396696 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-301104396692 : Int)-1) * 5549637096977754005149560340480000 < (-1519783954745849049745814188080659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123344297519824575428871759855615 rfl
  have hInt84 : (-1519783954745849049745814188080659 : Int) * 1099511627776 ≤ (-301104396692 : Int) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5426292799457929429720688580624384 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.hi))) = N3.frac (-301104396692) 1099511627776 := root129_rup_cert (-301104396692 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P01.g.lo = N3.frac (-37638049587) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-301104396696 : Int) * 137438953472 = (-37638049587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.lo))) = q11EdgeS003G006082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P01.g.hi = N3.frac (-75276099173) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-301104396692 : Int) * 274877906944 = (-75276099173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P01AtanValue.hi))) = q11EdgeS003G006082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P01.l.lo = N3.frac (1545599000433) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1545599000433 : Int) * 2199023255552 = (1545599000433 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.lo) = q11EdgeS003G006082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P01.l.hi = N3.frac (1545599000435) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1545599000435 : Int) * 2199023255552 = (1545599000435 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P01LogValue.hi) = q11EdgeS003G006082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P01.a.lo = N3.frac (401664564369) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401664564369 : Int) * 274877906944 = (401664564369 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G006082P01AtanValue.lo = q11EdgeS003G006082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P01.a.hi = N3.frac (803329128739) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803329128739 : Int) * 549755813888 = (803329128739 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G006082P01AtanValue.hi = q11EdgeS003G006082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P01_exact : edge (q11EdgeS003G006082X - pinnedEdge 1) q11EdgeS003G006082Y = q11EdgeS003G006082P01 := by
  rw [q11EdgeS003G006082P01U_exact]
  exact q11EdgeS003G006082P01AtU_exact

end Li2Lean.P0.Q11Data
end
