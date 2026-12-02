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
def q11EdgeS003G006082P03U : Rat := ((2217570559033323000951 : Rat) / 1261841384115940401250)
def q11EdgeS003G006082P03LogArgument : Rat := ((4995240937344368515437949875610380346904401 : Rat) / 1592243678667632248763072836642011001562500)
def q11EdgeS003G006082P03AtanArgument : Rat := ((2217570559033323000951 : Rat) / 278606807262500000000)
theorem q11EdgeS003G006082P03U_exact : q11EdgeS003G006082X - pinnedEdge 3 = q11EdgeS003G006082P03U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (20 : Int) * 5047365536463761605000) * (1261841384115940401250 : Int) = (2217570559033323000951 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 3) = N3.frac (2217570559033323000951) (1261841384115940401250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P03U = N3.frac (2217570559033323000951) (1261841384115940401250) := rfl
  have hInt9 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2217570559033323000951 : Int) * 1261841384115940401250 = (2217570559033323000951 : Int) * 1261841384115940401250 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 3) = q11EdgeS003G006082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P03LogArgument_exact : q11EdgeS003G006082P03U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P03LogArgument := by
  have hBridge1 : q11EdgeS003G006082P03U = N3.frac (2217570559033323000951) (1261841384115940401250) := rfl
  have hInt2 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217570559033323000951 : Int) * (2217570559033323000951 : Int) * (1592243678667632248763072836642011001562500 : Int) = (4917619184291364692694043625610380346904401 : Int) * 1261841384115940401250 * 1261841384115940401250 := rfl
  have hBridge6 : (q11EdgeS003G006082P03U * q11EdgeS003G006082P03U) = N3.frac (4917619184291364692694043625610380346904401) (1592243678667632248763072836642011001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03U ^ 2) = (q11EdgeS003G006082P03U * q11EdgeS003G006082P03U) := pow_two q11EdgeS003G006082P03U
  have hBridge8 : (q11EdgeS003G006082P03U ^ 2) = N3.frac (4917619184291364692694043625610380346904401) (1592243678667632248763072836642011001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4917619184291364692694043625610380346904401 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 1592243678667632248763072836642011001562500) * (1592243678667632248763072836642011001562500 : Int) = (4995240937344368515437949875610380346904401 : Int) * 1592243678667632248763072836642011001562500 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P03U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (4995240937344368515437949875610380346904401) (1592243678667632248763072836642011001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P03LogArgument = N3.frac (4995240937344368515437949875610380346904401) (1592243678667632248763072836642011001562500) := rfl
  have hInt23 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4995240937344368515437949875610380346904401 : Int) * 1592243678667632248763072836642011001562500 = (4995240937344368515437949875610380346904401 : Int) * 1592243678667632248763072836642011001562500 := rfl
  have hBridge26 : ((q11EdgeS003G006082P03U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P03AtanArgument_exact : q11EdgeS003G006082P03U / q11EdgeS003G006082Y = q11EdgeS003G006082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P03U = N3.frac (2217570559033323000951) (1261841384115940401250) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278606807262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2217570559033323000951 : Int) * 1009473107292752321 * (278606807262500000000 : Int) = (2217570559033323000951 : Int) * 1261841384115940401250 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P03U / q11EdgeS003G006082Y) = N3.frac (2217570559033323000951) (278606807262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P03AtanArgument = N3.frac (2217570559033323000951) (278606807262500000000) := rfl
  have hInt10 : (278606807262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (278606807262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2217570559033323000951 : Int) * 278606807262500000000 = (2217570559033323000951 : Int) * 278606807262500000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P03U / q11EdgeS003G006082Y) = q11EdgeS003G006082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P03LogK : Int := 2
def q11EdgeS003G006082P03LogDown : Rat := ((862356303833 : Rat) / 1099511627776)
def q11EdgeS003G006082P03LogUp : Rat := ((431178151917 : Rat) / 549755813888)
def q11EdgeS003G006082P03LogY : Rat := ((-237155323943 : Rat) / 1961867931609)
theorem q11EdgeS003G006082P03LogK_exact : logRed q11EdgeS003G006082P03LogArgument = q11EdgeS003G006082P03LogK := by
  have hBridge1 : q11EdgeS003G006082P03LogArgument = N3.frac (4995240937344368515437949875610380346904401) (1592243678667632248763072836642011001562500) := rfl
  have hInt2 : (1592243678667632248763072836642011001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-727435046079078504595455460202352036856899 : Int) * 4995240937344368515437949875610380346904401 + (2282133928441054740155258912618826822810541 : Int) * 1592243678667632248763072836642011001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P03LogArgument.num = (4995240937344368515437949875610380346904401 : Int) ∧ q11EdgeS003G006082P03LogArgument.den = (1592243678667632248763072836642011001562500 : Nat) := N3.canonical hInt2 (-727435046079078504595455460202352036856899) (2282133928441054740155258912618826822810541) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4995240937344368515437949875610380346904401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4995240937344368515437949875610380346904401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4995240937344368515437949875610380346904401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1592243678667632248763072836642011001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1592243678667632248763072836642011001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1592243678667632248763072836642011001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3184487357335264497526145673284022003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4995240937344368515437949875610380346904401 : Int) * 1 * (3184487357335264497526145673284022003125000 : Int) = (4995240937344368515437949875610380346904401 : Int) * 1592243678667632248763072836642011001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P03LogArgument / pow2z (1 : Int)) = N3.frac (4995240937344368515437949875610380346904401) (3184487357335264497526145673284022003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3184487357335264497526145673284022003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3184487357335264497526145673284022003124999 rfl
  have hInt41 : (4 : Int) * 3184487357335264497526145673284022003125000 < (4995240937344368515437949875610380346904401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2247773382692047556209266933695053028213202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4995240937344368515437949875610380346904401 : Int) - (Nat.log2 1592243678667632248763072836642011001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G006082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G006082P03LogDown_exact : rdn (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK) = q11EdgeS003G006082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogArgument = N3.frac (4995240937344368515437949875610380346904401) (1592243678667632248763072836642011001562500) := rfl
  have hInt10 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4995240937344368515437949875610380346904401 : Int) * 1 * (6368974714670528995052291346568044006250000 : Int) = (4995240937344368515437949875610380346904401 : Int) * 1592243678667632248763072836642011001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK) = N3.frac (4995240937344368515437949875610380346904401) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6368974714670528995052291346568044006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (862356303833 : Int) * 6368974714670528995052291346568044006250000 ≤ (4995240937344368515437949875610380346904401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3705468527834943072797157925097955211992176 rfl
  have hInt18 : (4995240937344368515437949875610380346904401 : Int) * 1099511627776 < ((862356303833 : Int)+1) * 6368974714670528995052291346568044006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2663506186835585922255133421470088794257823 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK)) = N3.frac (862356303833) 1099511627776 := root129_rdn_cert (862356303833 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P03LogDown = N3.frac (862356303833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862356303833 : Int) * 1099511627776 = (862356303833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK)) = q11EdgeS003G006082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P03LogUp_exact : rup (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK) = q11EdgeS003G006082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogArgument = N3.frac (4995240937344368515437949875610380346904401) (1592243678667632248763072836642011001562500) := rfl
  have hInt10 : (1592243678667632248763072836642011001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4995240937344368515437949875610380346904401 : Int) * 1 * (6368974714670528995052291346568044006250000 : Int) = (4995240937344368515437949875610380346904401 : Int) * 1592243678667632248763072836642011001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK) = N3.frac (4995240937344368515437949875610380346904401) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6368974714670528995052291346568044006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((862356303834 : Int)-1) * 6368974714670528995052291346568044006250000 < (4995240937344368515437949875610380346904401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3705468527834943072797157925097955211992175 rfl
  have hInt18 : (4995240937344368515437949875610380346904401 : Int) * 1099511627776 ≤ (862356303834 : Int) * 6368974714670528995052291346568044006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2663506186835585922255133421470088794257824 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK)) = N3.frac (862356303834) 1099511627776 := root129_rup_cert (862356303834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P03LogUp = N3.frac (431178151917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862356303834 : Int) * 549755813888 = (431178151917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P03LogArgument / pow2z q11EdgeS003G006082P03LogK)) = q11EdgeS003G006082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P03LogY_exact : logCoordinate q11EdgeS003G006082P03LogDown = q11EdgeS003G006082P03LogY := by
  have hBridge1 : q11EdgeS003G006082P03LogDown = N3.frac (862356303833) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((862356303833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-237155323943 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P03LogDown - (1 : Rat)) = N3.frac (-237155323943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((862356303833 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1961867931609 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P03LogDown + (1 : Rat)) = N3.frac (1961867931609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-237155323943 : Int) * 1099511627776 * (1961867931609 : Int) = (-237155323943 : Int) * 1099511627776 * (1961867931609 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P03LogDown - (1 : Rat)) / (q11EdgeS003G006082P03LogDown + (1 : Rat))) = N3.frac (-237155323943) (1961867931609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P03LogDown = ((q11EdgeS003G006082P03LogDown - (1 : Rat)) / (q11EdgeS003G006082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P03LogDown = N3.frac (-237155323943) (1961867931609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt23 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-237155323943 : Int) * 1961867931609 = (-237155323943 : Int) * 1961867931609 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P03LogDown = q11EdgeS003G006082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P03LogH0 : Rat := ((108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924 : Rat) / 108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795)
def q11EdgeS003G006082P03LogH1 : Rat := ((9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121 : Rat) / 28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195)
def q11EdgeS003G006082P03LogH2 : Rat := ((1478935203163638372515561172387640144497277541844931338876255456190575846944 : Rat) / 7317421713759491456432609677577286922157428683327349345205514664497223469595)
def q11EdgeS003G006082P03LogH3 : Rat := ((54943574140243900905477117313085947503308010895645 : Rat) / 380231894817897471102913812698797708605410934278799)
def q11EdgeS003G006082P03LogH4 : Rat := ((1586828422996448827267516 : Rat) / 14112727863944511638205897)
def q11EdgeS003G006082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P03LogP1 : Rat := ((56242647674509269067249 : Rat) / 3848925781075775901328881)
def q11EdgeS003G006082P03LogP2 : Rat := ((3163235417438982891717363593840508666484428001 : Rat) / 14814229668229771601412226468784326309301724712161)
def q11EdgeS003G006082P03LogP3 : Rat := ((177908735094549968122301525362162336003199802597915345150052567639249 : Rat) / 57018870496827206154020335149952885107720223506446878014588425957121221841)
def q11EdgeS003G006082P03LogP4 : Rat := ((10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001 : Rat) / 219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921)
def q11EdgeS003G006082P03LogP5 : Rat := ((562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249 : Rat) / 844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401)
def q11EdgeS003G006082P03LogP6 : Rat := ((31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001 : Rat) / 3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281)
theorem q11EdgeS003G006082P03LogH6_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 6 0 = q11EdgeS003G006082P03LogH6 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P03LogH5_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 5 1 = q11EdgeS003G006082P03LogH5 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56242647674509269067249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3848925781075775901328881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH6)) = q11EdgeS003G006082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 5 0 q11EdgeS003G006082P03LogH6 q11EdgeS003G006082P03LogH5 q11EdgeS003G006082P03LogH6_exact hBridge32
theorem q11EdgeS003G006082P03LogH4_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 4 2 = q11EdgeS003G006082P03LogH4 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH4 = N3.frac (1586828422996448827267516) (14112727863944511638205897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42338183591833534914617691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56242647674509269067249 : Int) * (1 : Int) * (42338183591833534914617691 : Int) = (56242647674509269067249 : Int) * 3848925781075775901328881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH5) = N3.frac (56242647674509269067249) (42338183591833534914617691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42338183591833534914617691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14112727863944511638205897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42338183591833534914617691 + (56242647674509269067249 : Int) * 9) * (14112727863944511638205897 : Int) = (1586828422996448827267516 : Int) * 9 * 42338183591833534914617691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH5)) = N3.frac (1586828422996448827267516) (14112727863944511638205897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14112727863944511638205897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14112727863944511638205897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1586828422996448827267516 : Int) * 14112727863944511638205897 = (1586828422996448827267516 : Int) * 14112727863944511638205897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH5)) = q11EdgeS003G006082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 4 1 q11EdgeS003G006082P03LogH5 q11EdgeS003G006082P03LogH4 q11EdgeS003G006082P03LogH5_exact hBridge32
theorem q11EdgeS003G006082P03LogH3_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 3 3 = q11EdgeS003G006082P03LogH3 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH3 = N3.frac (54943574140243900905477117313085947503308010895645) (380231894817897471102913812698797708605410934278799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P03LogH4 = N3.frac (1586828422996448827267516) (14112727863944511638205897) := rfl
  have hInt19 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14112727863944511638205897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54318842116842495871844830385542529800772990611257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56242647674509269067249 : Int) * (1586828422996448827267516 : Int) * (54318842116842495871844830385542529800772990611257 : Int) = (89247431914486433376040989649059671790717183484 : Int) * 3848925781075775901328881 * 14112727863944511638205897 := rfl
  have hBridge23 : ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH4) = N3.frac (89247431914486433376040989649059671790717183484) (54318842116842495871844830385542529800772990611257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54318842116842495871844830385542529800772990611257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380231894817897471102913812698797708605410934278799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54318842116842495871844830385542529800772990611257 + (89247431914486433376040989649059671790717183484 : Int) * 7) * (380231894817897471102913812698797708605410934278799 : Int) = (54943574140243900905477117313085947503308010895645 : Int) * 7 * 54318842116842495871844830385542529800772990611257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH4)) = N3.frac (54943574140243900905477117313085947503308010895645) (380231894817897471102913812698797708605410934278799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380231894817897471102913812698797708605410934278799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380231894817897471102913812698797708605410934278799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54943574140243900905477117313085947503308010895645 : Int) * 380231894817897471102913812698797708605410934278799 = (54943574140243900905477117313085947503308010895645 : Int) * 380231894817897471102913812698797708605410934278799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH4)) = q11EdgeS003G006082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 3 2 q11EdgeS003G006082P03LogH4 q11EdgeS003G006082P03LogH3 q11EdgeS003G006082P03LogH4_exact hBridge32
theorem q11EdgeS003G006082P03LogH2_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 2 4 = q11EdgeS003G006082P03LogH2 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH2 = N3.frac (1478935203163638372515561172387640144497277541844931338876255456190575846944) (7317421713759491456432609677577286922157428683327349345205514664497223469595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P03LogH3 = N3.frac (54943574140243900905477117313085947503308010895645) (380231894817897471102913812698797708605410934278799) := rfl
  have hInt19 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380231894817897471102913812698797708605410934278799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1463484342751898291286521935515457384431485736665469869041102932899444693919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56242647674509269067249 : Int) * (54943574140243900905477117313085947503308010895645 : Int) * (1463484342751898291286521935515457384431485736665469869041102932899444693919 : Int) = (3090172082348016245807847374436552013158361035892293967030504658226230605 : Int) * 3848925781075775901328881 * 380231894817897471102913812698797708605410934278799 := rfl
  have hBridge23 : ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH3) = N3.frac (3090172082348016245807847374436552013158361035892293967030504658226230605) (1463484342751898291286521935515457384431485736665469869041102932899444693919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1463484342751898291286521935515457384431485736665469869041102932899444693919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7317421713759491456432609677577286922157428683327349345205514664497223469595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1463484342751898291286521935515457384431485736665469869041102932899444693919 + (3090172082348016245807847374436552013158361035892293967030504658226230605 : Int) * 5) * (7317421713759491456432609677577286922157428683327349345205514664497223469595 : Int) = (1478935203163638372515561172387640144497277541844931338876255456190575846944 : Int) * 5 * 1463484342751898291286521935515457384431485736665469869041102932899444693919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH3)) = N3.frac (1478935203163638372515561172387640144497277541844931338876255456190575846944) (7317421713759491456432609677577286922157428683327349345205514664497223469595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7317421713759491456432609677577286922157428683327349345205514664497223469595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7317421713759491456432609677577286922157428683327349345205514664497223469595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1478935203163638372515561172387640144497277541844931338876255456190575846944 : Int) * 7317421713759491456432609677577286922157428683327349345205514664497223469595 = (1478935203163638372515561172387640144497277541844931338876255456190575846944 : Int) * 7317421713759491456432609677577286922157428683327349345205514664497223469595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH3)) = q11EdgeS003G006082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 2 3 q11EdgeS003G006082P03LogH3 q11EdgeS003G006082P03LogH2 q11EdgeS003G006082P03LogH3_exact hBridge32
theorem q11EdgeS003G006082P03LogH1_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 1 5 = q11EdgeS003G006082P03LogH1 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH1 = N3.frac (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121) (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P03LogH2 = N3.frac (1478935203163638372515561172387640144497277541844931338876255456190575846944) (7317421713759491456432609677577286922157428683327349345205514664497223469595) := rfl
  have hInt19 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7317421713759491456432609677577286922157428683327349345205514664497223469595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56242647674509269067249 : Int) * (1478935203163638372515561172387640144497277541844931338876255456190575846944 : Int) * (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) = (83179231564961299104776328528876566235258485028821661348893578456494658906853563152613359067137056 : Int) * 3848925781075775901328881 * 7317421713759491456432609677577286922157428683327349345205514664497223469595 := rfl
  have hBridge23 : ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH2) = N3.frac (83179231564961299104776328528876566235258485028821661348893578456494658906853563152613359067137056) (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 + (83179231564961299104776328528876566235258485028821661348893578456494658906853563152613359067137056 : Int) * 3) * (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) = (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121 : Int) * 3 * 28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH2)) = N3.frac (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121) (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121 : Int) * 28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 = (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121 : Int) * 28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH2)) = q11EdgeS003G006082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 1 4 q11EdgeS003G006082P03LogH2 q11EdgeS003G006082P03LogH1 q11EdgeS003G006082P03LogH2_exact hBridge32
theorem q11EdgeS003G006082P03LogH0_exact : hsum (q11EdgeS003G006082P03LogY ^ 2) 0 6 = q11EdgeS003G006082P03LogH0 := by
  have hBridge1 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt2 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge6 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge8 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P03LogH0 = N3.frac (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924) (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P03LogH1 = N3.frac (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121) (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195) := rfl
  have hInt19 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56242647674509269067249 : Int) * (9471250259929159074396896398593288502404798124015758821256695249434167558544850168978086219733428121 : Int) * (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) = (532688191406300028805960569827796846087920253967445729041737503348593774756394364088524779328549674014251583950606856709129 : Int) * 3848925781075775901328881 * 28164213085092593325876360210193235808508618916960811479723405012933018698913989817476418581998873195 := rfl
  have hBridge23 : ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH1) = N3.frac (532688191406300028805960569827796846087920253967445729041737503348593774756394364088524779328549674014251583950606856709129) (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 + (532688191406300028805960569827796846087920253967445729041737503348593774756394364088524779328549674014251583950606856709129 : Int) * 1) * (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) = (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924 : Int) * 1 * 108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH1)) = N3.frac (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924) (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924 : Int) * 108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 = (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924 : Int) * 108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P03LogY ^ 2) * q11EdgeS003G006082P03LogH1)) = q11EdgeS003G006082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 0 5 q11EdgeS003G006082P03LogH1 q11EdgeS003G006082P03LogH0 q11EdgeS003G006082P03LogH1_exact hBridge32
theorem q11EdgeS003G006082P03LogP0_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P03LogP0 := by
  have hBridge1 : q11EdgeS003G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P03LogP1_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P03LogP1 := by
  have hBridge1 : q11EdgeS003G006082P03LogP1 = N3.frac (56242647674509269067249) (3848925781075775901328881) := rfl
  have hBridge2 : q11EdgeS003G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt4 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge8 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge10 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56242647674509269067249 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1 * 3848925781075775901328881 := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogP0 * (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56242647674509269067249 : Int) * 3848925781075775901328881 = (56242647674509269067249 : Int) * 3848925781075775901328881 := rfl
  have hBridge19 : (q11EdgeS003G006082P03LogP0 * (q11EdgeS003G006082P03LogY ^ 2)) = q11EdgeS003G006082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 0 q11EdgeS003G006082P03LogP0 q11EdgeS003G006082P03LogP1 q11EdgeS003G006082P03LogP0_exact hBridge19
theorem q11EdgeS003G006082P03LogP2_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P03LogP2 := by
  have hBridge1 : q11EdgeS003G006082P03LogP2 = N3.frac (3163235417438982891717363593840508666484428001) (14814229668229771601412226468784326309301724712161) := rfl
  have hBridge2 : q11EdgeS003G006082P03LogP1 = N3.frac (56242647674509269067249) (3848925781075775901328881) := rfl
  have hBridge3 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt4 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge8 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge10 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge9.trans hBridge8
  have hInt11 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14814229668229771601412226468784326309301724712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56242647674509269067249 : Int) * (56242647674509269067249 : Int) * (14814229668229771601412226468784326309301724712161 : Int) = (3163235417438982891717363593840508666484428001 : Int) * 3848925781075775901328881 * 3848925781075775901328881 := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogP1 * (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (3163235417438982891717363593840508666484428001) (14814229668229771601412226468784326309301724712161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14814229668229771601412226468784326309301724712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14814229668229771601412226468784326309301724712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3163235417438982891717363593840508666484428001 : Int) * 14814229668229771601412226468784326309301724712161 = (3163235417438982891717363593840508666484428001 : Int) * 14814229668229771601412226468784326309301724712161 := rfl
  have hBridge19 : (q11EdgeS003G006082P03LogP1 * (q11EdgeS003G006082P03LogY ^ 2)) = q11EdgeS003G006082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 1 q11EdgeS003G006082P03LogP1 q11EdgeS003G006082P03LogP2 q11EdgeS003G006082P03LogP1_exact hBridge19
theorem q11EdgeS003G006082P03LogP3_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P03LogP3 := by
  have hBridge1 : q11EdgeS003G006082P03LogP3 = N3.frac (177908735094549968122301525362162336003199802597915345150052567639249) (57018870496827206154020335149952885107720223506446878014588425957121221841) := rfl
  have hBridge2 : q11EdgeS003G006082P03LogP2 = N3.frac (3163235417438982891717363593840508666484428001) (14814229668229771601412226468784326309301724712161) := rfl
  have hBridge3 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt4 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge8 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge10 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge9.trans hBridge8
  have hInt11 : (14814229668229771601412226468784326309301724712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57018870496827206154020335149952885107720223506446878014588425957121221841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3163235417438982891717363593840508666484428001 : Int) * (56242647674509269067249 : Int) * (57018870496827206154020335149952885107720223506446878014588425957121221841 : Int) = (177908735094549968122301525362162336003199802597915345150052567639249 : Int) * 14814229668229771601412226468784326309301724712161 * 3848925781075775901328881 := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogP2 * (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (177908735094549968122301525362162336003199802597915345150052567639249) (57018870496827206154020335149952885107720223506446878014588425957121221841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57018870496827206154020335149952885107720223506446878014588425957121221841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57018870496827206154020335149952885107720223506446878014588425957121221841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177908735094549968122301525362162336003199802597915345150052567639249 : Int) * 57018870496827206154020335149952885107720223506446878014588425957121221841 = (177908735094549968122301525362162336003199802597915345150052567639249 : Int) * 57018870496827206154020335149952885107720223506446878014588425957121221841 := rfl
  have hBridge19 : (q11EdgeS003G006082P03LogP2 * (q11EdgeS003G006082P03LogY ^ 2)) = q11EdgeS003G006082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 2 q11EdgeS003G006082P03LogP2 q11EdgeS003G006082P03LogP3 q11EdgeS003G006082P03LogP2_exact hBridge19
theorem q11EdgeS003G006082P03LogP4_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P03LogP4 := by
  have hBridge1 : q11EdgeS003G006082P03LogP4 = N3.frac (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001) (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921) := rfl
  have hBridge2 : q11EdgeS003G006082P03LogP3 = N3.frac (177908735094549968122301525362162336003199802597915345150052567639249) (57018870496827206154020335149952885107720223506446878014588425957121221841) := rfl
  have hBridge3 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt4 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge8 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge10 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge9.trans hBridge8
  have hInt11 : (57018870496827206154020335149952885107720223506446878014588425957121221841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177908735094549968122301525362162336003199802597915345150052567639249 : Int) * (56242647674509269067249 : Int) * (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 : Int) = (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001 : Int) * 57018870496827206154020335149952885107720223506446878014588425957121221841 * 3848925781075775901328881 := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogP3 * (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001) (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001 : Int) * 219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 = (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001 : Int) * 219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 := rfl
  have hBridge19 : (q11EdgeS003G006082P03LogP3 * (q11EdgeS003G006082P03LogY ^ 2)) = q11EdgeS003G006082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 3 q11EdgeS003G006082P03LogP3 q11EdgeS003G006082P03LogP4 q11EdgeS003G006082P03LogP3_exact hBridge19
theorem q11EdgeS003G006082P03LogP5_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P03LogP5 := by
  have hBridge1 : q11EdgeS003G006082P03LogP5 = N3.frac (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249) (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401) := rfl
  have hBridge2 : q11EdgeS003G006082P03LogP4 = N3.frac (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001) (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921) := rfl
  have hBridge3 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt4 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge8 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge10 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge9.trans hBridge8
  have hInt11 : (219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10006058306140376350267586927025938696397090163914971138300932499129766608021783820152856001 : Int) * (56242647674509269067249 : Int) * (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 : Int) = (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249 : Int) * 219461400663059168773062547092414824481885342210084245296546013087789756095433686889426638301289921 * 3848925781075775901328881 := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogP4 * (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249) (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249 : Int) * 844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 = (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249 : Int) * 844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 := rfl
  have hBridge19 : (q11EdgeS003G006082P03LogP4 * (q11EdgeS003G006082P03LogY ^ 2)) = q11EdgeS003G006082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 4 q11EdgeS003G006082P03LogP4 q11EdgeS003G006082P03LogP5 q11EdgeS003G006082P03LogP4_exact hBridge19
theorem q11EdgeS003G006082P03LogP6_exact : (q11EdgeS003G006082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P03LogP6 := by
  have hBridge1 : q11EdgeS003G006082P03LogP6 = N3.frac (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001) (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281) := rfl
  have hBridge2 : q11EdgeS003G006082P03LogP5 = N3.frac (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249) (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401) := rfl
  have hBridge3 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hInt4 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge8 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge10 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge9.trans hBridge8
  have hInt11 : (844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562767211922850193834269125512046811666468921317423431330032803403961046613317976258529181336261956618232682211249 : Int) * (56242647674509269067249 : Int) * (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 : Int) = (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001 : Int) * 844690642963048814461212566671079449015454708259572969778893338231002911550475024041622996850217339760916176457160351508401 * 3848925781075775901328881 := rfl
  have hBridge15 : (q11EdgeS003G006082P03LogP5 * (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001) (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001 : Int) * 3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 = (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001 : Int) * 3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 := rfl
  have hBridge19 : (q11EdgeS003G006082P03LogP5 * (q11EdgeS003G006082P03LogY ^ 2)) = q11EdgeS003G006082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03LogY ^ 2) 5 q11EdgeS003G006082P03LogP5 q11EdgeS003G006082P03LogP6 q11EdgeS003G006082P03LogP5_exact hBridge19
def q11EdgeS003G006082P03LogPositive : QI := ⟨((1257117280849 : Rat) / 1099511627776), ((1257117280857 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P03LogPositive_exact : logPos q11EdgeS003G006082P03LogArgument q11EdgeS003G006082P03LogK = q11EdgeS003G006082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P03LogArgument q11EdgeS003G006082P03LogK q11EdgeS003G006082P03LogDown q11EdgeS003G006082P03LogUp q11EdgeS003G006082P03LogY q11EdgeS003G006082P03LogH0 q11EdgeS003G006082P03LogP6 q11EdgeS003G006082P03LogPositive
    q11EdgeS003G006082P03LogDown_exact q11EdgeS003G006082P03LogUp_exact q11EdgeS003G006082P03LogY_exact q11EdgeS003G006082P03LogH0_exact q11EdgeS003G006082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P03LogDown = N3.frac (862356303833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P03LogUp = N3.frac (431178151917) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082P03LogY = N3.frac (-237155323943) (1961867931609) := rfl
  have hBridge7 : q11EdgeS003G006082P03LogH0 = N3.frac (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924) (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795) := rfl
  have hBridge8 : q11EdgeS003G006082P03LogP6 = N3.frac (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001) (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (862356303833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862356303832 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1961867931609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961867931608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-237155323943 : Int) * 1 < (0 : Int) * 1961867931609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237155323942 rfl
  have hBridge16 : q11EdgeS003G006082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082P03LogY) = N3.frac (237155323943) (1961867931609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-237155323943) (1961867931609))
  have hInt18 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-237155323943 : Int) * (108934654038330897884661573292616326136404607813945976850666382576327300757067355782763476041773108276665160895952851966953924 : Int) * (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) = (-25834433167078997226862968865134461954889572371434227213121364895308871934237097907331706496435420893458540700021914725877682577175002332 : Int) * 1961867931609 * 108401965846924597855855612722788529290316687559978531121624645072978706982310961418674951262444558602650909312002245110244795 := rfl
  have hBridge22 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0) = N3.frac (-25834433167078997226862968865134461954889572371434227213121364895308871934237097907331706496435420893458540700021914725877682577175002332) (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25834433167078997226862968865134461954889572371434227213121364895308871934237097907331706496435420893458540700021914725877682577175002332 : Int) * (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) = (-51668866334157994453725937730268923909779144742868454426242729790617743868474195814663412992870841786917081400043829451755365154350004664 : Int) * 1 * 212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) = N3.frac (-51668866334157994453725937730268923909779144742868454426242729790617743868474195814663412992870841786917081400043829451755365154350004664) (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6378330050584264377707109064984878575016182658283745806268144096252180437891513865903444598913632011949580919270672640882985886596015716413514735350832164043129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237155323943 : Int) * (31651518022942755454797675803433670759593403330616880964615939579836911849963241689199847739493263229308898976226575806941396213005284001 : Int) * (6378330050584264377707109064984878575016182658283745806268144096252180437891513865903444598913632011949580919270672640882985886596015716413514735350832164043129 : Int) = (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * 1961867931609 * 3251151592733952007155843709352609707355700360089184967147429482733818071113890214557508590137665734929505041539212595746133033552614148408735429281 := rfl
  have hBridge32 : ((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) = N3.frac (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943) (6378330050584264377707109064984878575016182658283745806268144096252180437891513865903444598913632011949580919270672640882985886596015716413514735350832164043129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1961867931609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-237155323943 : Int) * (-237155323943 : Int) * (3848925781075775901328881 : Int) = (56242647674509269067249 : Int) * 1961867931609 * 1961867931609 := rfl
  have hBridge37 : (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) = N3.frac (56242647674509269067249) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082P03LogY ^ 2) = (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogY) := pow_two q11EdgeS003G006082P03LogY
  have hBridge39 : (q11EdgeS003G006082P03LogY ^ 2) = N3.frac (56242647674509269067249) (3848925781075775901328881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3848925781075775901328881 - (56242647674509269067249 : Int) * 1) * (3848925781075775901328881 : Int) = (3792683133401266632261632 : Int) * 1 * 3848925781075775901328881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2)) = N3.frac (3792683133401266632261632) (3848925781075775901328881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6378330050584264377707109064984878575016182658283745806268144096252180437891513865903444598913632011949580919270672640882985886596015716413514735350832164043129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3848925781075775901328881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6285126338641946966167577324001315373052874487283490404487696544717918959953604997520849913531949949799625339259459634535935327520144745928391575398625300185088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3792683133401266632261632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * 3848925781075775901328881 * (6285126338641946966167577324001315373052874487283490404487696544717918959953604997520849913531949949799625339259459634535935327520144745928391575398625300185088 : Int) = (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * 6378330050584264377707109064984878575016182658283745806268144096252180437891513865903444598913632011949580919270672640882985886596015716413514735350832164043129 * (3792683133401266632261632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))) = N3.frac (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943) (6285126338641946966167577324001315373052874487283490404487696544717918959953604997520849913531949949799625339259459634535935327520144745928391575398625300185088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6285126338641946966167577324001315373052874487283490404487696544717918959953604997520849913531949949799625339259459634535935327520144745928391575398625300185088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * (3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 : Int) = (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * 1 * 6285126338641946966167577324001315373052874487283490404487696544717918959953604997520849913531949949799625339259459634535935327520144745928391575398625300185088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2)))) = N3.frac (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943) (3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G006082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G006082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((431178151917 : Int) * 1099511627776 - (862356303833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G006082P03LogUp - q11EdgeS003G006082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (862356303833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (862356303833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (862356303833 : Int) = (1 : Int) * 1099511627776 * (862356303833 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082P03LogUp - q11EdgeS003G006082P03LogDown) / q11EdgeS003G006082P03LogDown) = N3.frac (1) (862356303833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-51668866334157994453725937730268923909779144742868454426242729790617743868474195814663412992870841786917081400043829451755365154350004664 : Int) * 3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 - (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * 212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155) * (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) = (-293945456804178274476514056741159059476490024087416233743154738738221205266315809295441376119540291535935936617377155684249073637641050854304080692534438104715527 : Int) * 212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 * 3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) = N3.frac (-293945456804178274476514056741159059476490024087416233743154738738221205266315809295441376119540291535935936617377155684249073637641050854304080692534438104715527) (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-293945456804178274476514056741159059476490024087416233743154738738221205266315809295441376119540291535935936617377155684249073637641050854304080692534438104715527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440) * (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 : Int) = (131923086129810141991365902700041348913157782684661395850615650901618796096188915357471236795630430702911159111679007586237945486332139549059685467562596607711419708343800439721 : Int) * 1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogK : Rat) * L2.lo)) = N3.frac (131923086129810141991365902700041348913157782684661395850615650901618796096188915357471236795630430702911159111679007586237945486332139549059685467562596607711419708343800439721) (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-51668866334157994453725937730268923909779144742868454426242729790617743868474195814663412992870841786917081400043829451755365154350004664 : Int) * 3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 + (7506326010018692076027573098686804980704980441838301535187763471637538140886767995444592415125801115812922228719674641260833446911981556827870135943 : Int) * 212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155) * (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) = (-293945456798398403448799663842617828190501184252273398802939246556126627393154904926958564763047955376289069758201205568134924163870209100181854893776978100039417 : Int) * 212670340518455420709251567261410476657504712495871381980027777241003488723885692029304026898750989506819726756220881852800190142308225155 * 3142563169320973483083788662000657686526437243641745202243848272358959479976802498760424956765974974899812669629729817267967663760072372964195787699312650092544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) = N3.frac (-293945456798398403448799663842617828190501184252273398802939246556126627393154904926958564763047955376289069758201205568134924163870209100181854893776978100039417) (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862356303833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-293945456798398403448799663842617828190501184252273398802939246556126627393154904926958564763047955376289069758201205568134924163870209100181854893776978100039417 : Int) * 862356303833 + (1 : Int) * 1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440) * (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) = (-293945456796995402375100925078257907643647548750077040454442887970844257301499199694127598253518577580442045420517601248822604391029162004859545139420452740607737 : Int) * 1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 * 862356303833 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogUp - q11EdgeS003G006082P03LogDown) / q11EdgeS003G006082P03LogDown)) = N3.frac (-293945456796995402375100925078257907643647548750077040454442887970844257301499199694127598253518577580442045420517601248822604391029162004859545139420452740607737) (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-293945456796995402375100925078257907643647548750077040454442887970844257301499199694127598253518577580442045420517601248822604391029162004859545139420452740607737 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440) * (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 : Int) = (131923086130495154055711539573599231357045206448611715112866284851373615181361985575655724774146423046769822519345152449948284555910956993740936102157441529900199611424594844759 : Int) * 1209886820188574790987258634870253209312678338802071902863881584858199399791068962022763608354900365336427877807445979648167550547627863591215378264235370285629440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogUp - q11EdgeS003G006082P03LogDown) / q11EdgeS003G006082P03LogDown)) + ((q11EdgeS003G006082P03LogK : Rat) * L2.hi)) = N3.frac (131923086130495154055711539573599231357045206448611715112866284851373615181361985575655724774146423046769822519345152449948284555910956993740936102157441529900199611424594844759) (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1257117280849 : Int) * 115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 ≤ (131923086129810141991365902700041348913157782684661395850615650901618796096188915357471236795630430702911159111679007586237945486332139549059685467562596607711419708343800439721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103912501664019536553863690805416217223512090988614889404226157233472492682972865121234232875515693139881611875510562288807041911798602410537006997625773329019190515741277290496 rfl
  have hInt115 : (131923086129810141991365902700041348913157782684661395850615650901618796096188915357471236795630430702911159111679007586237945486332139549059685467562596607711419708343800439721 : Int) * 1099511627776 < ((1257117280849 : Int)+1) * 115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11471296953207520997258844410939412631899280128220886244261084974836623660627309021866849769414227565573012091416582681912061953598647153749737908249944814980809484258722709503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogK : Rat) * L2.lo))) = N3.frac (1257117280849) 1099511627776 := root129_rdn_cert (1257117280849 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1257117280857 : Int)-1) * 115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 < (131923086130495154055711539573599231357045206448611715112866284851373615181361985575655724774146423046769822519345152449948284555910956993740936102157441529900199611424594844759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49404641258299384825040762725241092231752813202846423247664790214342300553345498850749113204998768444389260371797128847268206184644574171340711310569198320778964042266112425983 rfl
  have hInt119 : (131923086130495154055711539573599231357045206448611715112866284851373615181361985575655724774146423046769822519345152449948284555910956993740936102157441529900199611424594844759 : Int) * 1099511627776 ≤ (1257117280857 : Int) * 115383798617227057551122535216355629855411371116835775648487242208309116343600174143101082644929920705454623966927144970719103865397249564286744905875718144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65979157358927672726081772491114537623658557913989352400822451993966815790254675292351969439931152261065363595130016123450897680752675392946033595306519823221035957733887574016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogUp - q11EdgeS003G006082P03LogDown) / q11EdgeS003G006082P03LogDown)) + ((q11EdgeS003G006082P03LogK : Rat) * L2.hi))) = N3.frac (1257117280857) 1099511627776 := root129_rup_cert (1257117280857 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082P03LogPositive.lo = N3.frac (1257117280849) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G006082P03LogPositive.hi = N3.frac (1257117280857) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1257117280849 : Int) * 1099511627776 = (1257117280849 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogK : Rat) * L2.lo))) = q11EdgeS003G006082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1257117280857 : Int) * 1099511627776 = (1257117280857 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082P03LogY * q11EdgeS003G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P03LogY) * q11EdgeS003G006082P03LogP6) / ((1 : Rat) - (q11EdgeS003G006082P03LogY ^ 2))))) + ((q11EdgeS003G006082P03LogUp - q11EdgeS003G006082P03LogDown) / q11EdgeS003G006082P03LogDown)) + ((q11EdgeS003G006082P03LogK : Rat) * L2.hi))) = q11EdgeS003G006082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082P03LogValue : QI := ⟨((1257117280849 : Rat) / 1099511627776), ((1257117280857 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P03LogValue_exact : logI q11EdgeS003G006082P03LogArgument = q11EdgeS003G006082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P03LogArgument q11EdgeS003G006082P03LogK q11EdgeS003G006082P03LogPositive q11EdgeS003G006082P03LogValue q11EdgeS003G006082P03LogK_exact q11EdgeS003G006082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P03LogArgument = N3.frac (4995240937344368515437949875610380346904401) (1592243678667632248763072836642011001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1592243678667632248763072836642011001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1592243678667632248763072836642011001562499 rfl
  have hInt7 : (0 : Int) * 1592243678667632248763072836642011001562500 < (4995240937344368515437949875610380346904401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4995240937344368515437949875610380346904400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P03LogPositive.lo = N3.frac (1257117280849) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082P03LogPositive.hi = N3.frac (1257117280857) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082P03LogValue.lo = N3.frac (1257117280849) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082P03LogValue.hi = N3.frac (1257117280857) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1257117280849 : Int) * 1099511627776 = (1257117280849 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082P03LogPositive.lo = q11EdgeS003G006082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257117280857 : Int) * 1099511627776 = (1257117280857 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082P03LogPositive.hi = q11EdgeS003G006082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P03AtanMagnitude : Rat := ((2217570559033323000951 : Rat) / 278606807262500000000)
def q11EdgeS003G006082P03AtanReduced : Rat := ((278606807262500000000 : Rat) / 2217570559033323000951)
def q11EdgeS003G006082P03AtanRatio : Rat := ((-1103143329983323000951 : Rat) / 9148889043395792003804)
def q11EdgeS003G006082P03AtanDown : Rat := ((-132575541431 : Rat) / 1099511627776)
def q11EdgeS003G006082P03AtanUp : Rat := ((-66287770715 : Rat) / 549755813888)
def q11EdgeS003G006082P03AtanIndex : Nat := 1
theorem q11EdgeS003G006082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P03AtanArgument = q11EdgeS003G006082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P03AtanArgument = N3.frac (2217570559033323000951) (278606807262500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (278606807262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278606807262499999999 rfl
  have hInt5 : (0 : Int) * 278606807262500000000 ≤ (2217570559033323000951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217570559033323000951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P03AtanMagnitude = N3.frac (2217570559033323000951) (278606807262500000000) := rfl
  have hInt8 : (278606807262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (278606807262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2217570559033323000951 : Int) * 278606807262500000000 = (2217570559033323000951 : Int) * 278606807262500000000 := rfl
  have hBridge11 : q11EdgeS003G006082P03AtanArgument = q11EdgeS003G006082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P03AtanMagnitude = q11EdgeS003G006082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P03AtanMagnitude = N3.frac (2217570559033323000951) (278606807262500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (278606807262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278606807262499999999 rfl
  have hInt5 : (1 : Int) * 278606807262500000000 < (2217570559033323000951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938963751770823000950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (278606807262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 278606807262500000000 * (2217570559033323000951 : Int) = (278606807262500000000 : Int) * 1 * (2217570559033323000951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P03AtanMagnitude) = N3.frac (278606807262500000000) (2217570559033323000951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P03AtanReduced = N3.frac (278606807262500000000) (2217570559033323000951) := rfl
  have hInt14 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278606807262500000000 : Int) * 2217570559033323000951 = (278606807262500000000 : Int) * 2217570559033323000951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P03AtanMagnitude) = q11EdgeS003G006082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P03AtanIndex_exact : atIdx q11EdgeS003G006082P03AtanReduced = q11EdgeS003G006082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P03AtanReduced = N3.frac (278606807262500000000) (2217570559033323000951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2217570559033323000951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217570559033323000950 rfl
  have hInt12 : (1 : Int) * 2217570559033323000951 ≤ (278606807262500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11283899066676999049 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2217570559033323000951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217570559033323000950 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (278606807262500000000 : Int) * 8 < (3 : Int) * 2217570559033323000951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4423857218999969002852 rfl
  have hBridge25 : q11EdgeS003G006082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G006082P03AtanIndex]
theorem q11EdgeS003G006082P03AtanRatio_exact : (q11EdgeS003G006082P03AtanReduced - (q11EdgeS003G006082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P03AtanReduced * ((q11EdgeS003G006082P03AtanIndex : Rat) / 4)) = q11EdgeS003G006082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P03AtanReduced = N3.frac (278606807262500000000) (2217570559033323000951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G006082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G006082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8870282236133292003804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((278606807262500000000 : Int) * 4 - (1 : Int) * 2217570559033323000951) * (8870282236133292003804 : Int) = (-1103143329983323000951 : Int) * 2217570559033323000951 * 4 := rfl
  have hBridge16 : (q11EdgeS003G006082P03AtanReduced - ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1103143329983323000951) (8870282236133292003804) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278606807262500000000 : Int) * (1 : Int) * (2217570559033323000951 : Int) = (69651701815625000000 : Int) * 2217570559033323000951 * 4 := rfl
  have hBridge22 : (q11EdgeS003G006082P03AtanReduced * ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (69651701815625000000) (2217570559033323000951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2217570559033323000951 + (69651701815625000000 : Int) * 1) * (2217570559033323000951 : Int) = (2287222260848948000951 : Int) * 1 * 2217570559033323000951 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P03AtanReduced * ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2287222260848948000951) (2217570559033323000951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8870282236133292003804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2217570559033323000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9148889043395792003804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2287222260848948000951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1103143329983323000951 : Int) * 2217570559033323000951 * (9148889043395792003804 : Int) = (-1103143329983323000951 : Int) * 8870282236133292003804 * (2287222260848948000951 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P03AtanReduced - ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P03AtanReduced * ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1103143329983323000951) (9148889043395792003804) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P03AtanRatio = N3.frac (-1103143329983323000951) (9148889043395792003804) := rfl
  have hInt35 : (9148889043395792003804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9148889043395792003804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1103143329983323000951 : Int) * 9148889043395792003804 = (-1103143329983323000951 : Int) * 9148889043395792003804 := rfl
  have hBridge38 : ((q11EdgeS003G006082P03AtanReduced - ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P03AtanReduced * ((q11EdgeS003G006082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P03AtanDown_exact : rdn q11EdgeS003G006082P03AtanRatio = q11EdgeS003G006082P03AtanDown := by
  have hBridge1 : q11EdgeS003G006082P03AtanRatio = N3.frac (-1103143329983323000951) (9148889043395792003804) := rfl
  have hInt2 : 0 < (9148889043395792003804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132575541431 : Int) * 9148889043395792003804 ≤ (-1103143329983323000951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140200022160505588548 rfl
  have hInt4 : (-1103143329983323000951 : Int) * 1099511627776 < ((-132575541431 : Int)+1) * 9148889043395792003804 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9008689021235286415255 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P03AtanRatio) = N3.frac (-132575541431) 1099511627776 := root129_rdn_cert (-132575541431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132575541431 : Int) * 1099511627776 = (-132575541431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P03AtanRatio) = q11EdgeS003G006082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P03AtanUp_exact : rup q11EdgeS003G006082P03AtanRatio = q11EdgeS003G006082P03AtanUp := by
  have hBridge1 : q11EdgeS003G006082P03AtanRatio = N3.frac (-1103143329983323000951) (9148889043395792003804) := rfl
  have hInt2 : 0 < (9148889043395792003804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132575541430 : Int)-1) * 9148889043395792003804 < (-1103143329983323000951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140200022160505588547 rfl
  have hInt4 : (-1103143329983323000951 : Int) * 1099511627776 ≤ (-132575541430 : Int) * 9148889043395792003804 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9008689021235286415256 rfl
  have hBridge5 : (rup q11EdgeS003G006082P03AtanRatio) = N3.frac (-132575541430) 1099511627776 := root129_rup_cert (-132575541430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P03AtanUp = N3.frac (-66287770715) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132575541430 : Int) * 549755813888 = (-66287770715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P03AtanRatio) = q11EdgeS003G006082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P03AtanH0 : Rat := ((8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G006082P03AtanH1 : Rat := ((2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G006082P03AtanH2 : Rat := ((1211851652680121365786554388819900841125649022024529423260424124623815803893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082P03AtanH3 : Rat := ((143071996697824774939873762324072499994980841462175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082P03AtanH4 : Rat := ((13139997548089415744018087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P03AtanP1 : Rat := ((17576274185722797527761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P03AtanP2 : Rat := ((308925414251705589281857406565707413565673121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P03AtanP3 : Rat := ((5429757783825974566798598619582444912193279646708019510672649012081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P03AtanP4 : Rat := ((95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P03AtanP5 : Rat := ((1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P03AtanP6 : Rat := ((29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P03AtanH6_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 6 0 = q11EdgeS003G006082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P03AtanH5_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 5 1 = q11EdgeS003G006082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17576274185722797527761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH6)) = q11EdgeS003G006082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P03AtanDown ^ 2) 5 0 q11EdgeS003G006082P03AtanH6 q11EdgeS003G006082P03AtanH5 q11EdgeS003G006082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a37c4969c353d0e : q11EdgeS003G006082P03AtanH4 = N3.frac (13139997548089415744018087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanH4_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 4 2 = q11EdgeS003G006082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH4 = N3.frac (13139997548089415744018087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a37c4969c353d0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17576274185722797527761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17576274185722797527761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH5) = N3.frac (-17576274185722797527761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17576274185722797527761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13139997548089415744018087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH5)) = N3.frac (13139997548089415744018087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13139997548089415744018087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13139997548089415744018087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH5)) = q11EdgeS003G006082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P03AtanDown ^ 2) 4 1 q11EdgeS003G006082P03AtanH5 q11EdgeS003G006082P03AtanH4 q11EdgeS003G006082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3fedbe18b2cfbcc0 : q11EdgeS003G006082P03AtanH3 = N3.frac (143071996697824774939873762324072499994980841462175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanH3_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 3 3 = q11EdgeS003G006082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH3 = N3.frac (143071996697824774939873762324072499994980841462175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fedbe18b2cfbcc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P03AtanH4 = N3.frac (13139997548089415744018087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a37c4969c353d0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17576274185722797527761 : Int) * (13139997548089415744018087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-230952199704944851755862302119931278708068613207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH4) = N3.frac (-230952199704944851755862302119931278708068613207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-230952199704944851755862302119931278708068613207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143071996697824774939873762324072499994980841462175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH4)) = N3.frac (143071996697824774939873762324072499994980841462175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143071996697824774939873762324072499994980841462175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143071996697824774939873762324072499994980841462175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH4)) = q11EdgeS003G006082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P03AtanDown ^ 2) 3 2 q11EdgeS003G006082P03AtanH4 q11EdgeS003G006082P03AtanH3 q11EdgeS003G006082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4f41355d10f88ce : q11EdgeS003G006082P03AtanH2 = N3.frac (1211851652680121365786554388819900841125649022024529423260424124623815803893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanH2_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 2 4 = q11EdgeS003G006082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH2 = N3.frac (1211851652680121365786554388819900841125649022024529423260424124623815803893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4f41355d10f88ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P03AtanH3 = N3.frac (143071996697824774939873762324072499994980841462175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fedbe18b2cfbcc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17576274185722797527761 : Int) * (143071996697824774939873762324072499994980841462175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2514672642259794922934155838988338068559463702054902943569794574393940175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH3) = N3.frac (-2514672642259794922934155838988338068559463702054902943569794574393940175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2514672642259794922934155838988338068559463702054902943569794574393940175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211851652680121365786554388819900841125649022024529423260424124623815803893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH3)) = N3.frac (1211851652680121365786554388819900841125649022024529423260424124623815803893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211851652680121365786554388819900841125649022024529423260424124623815803893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211851652680121365786554388819900841125649022024529423260424124623815803893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH3)) = q11EdgeS003G006082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P03AtanDown ^ 2) 2 3 q11EdgeS003G006082P03AtanH3 q11EdgeS003G006082P03AtanH2 q11EdgeS003G006082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_21d4e5d44c33ebe9 : q11EdgeS003G006082P03AtanH1 = N3.frac (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanH1_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 1 5 = q11EdgeS003G006082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH1 = N3.frac (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21d4e5d44c33ebe9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P03AtanH2 = N3.frac (1211851652680121365786554388819900841125649022024529423260424124623815803893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4f41355d10f88ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17576274185722797527761 : Int) * (1211851652680121365786554388819900841125649022024529423260424124623815803893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21299836919927126602711431877253632049590119913423016488311048380008834275509975029401101199373573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH2) = N3.frac (-21299836919927126602711431877253632049590119913423016488311048380008834275509975029401101199373573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21299836919927126602711431877253632049590119913423016488311048380008834275509975029401101199373573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH2)) = N3.frac (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH2)) = q11EdgeS003G006082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P03AtanDown ^ 2) 1 4 q11EdgeS003G006082P03AtanH2 q11EdgeS003G006082P03AtanH1 q11EdgeS003G006082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80875ec765b5362c : q11EdgeS003G006082P03AtanH0 = N3.frac (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanH0_exact : hsum (-q11EdgeS003G006082P03AtanDown ^ 2) 0 6 = q11EdgeS003G006082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge8 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (-17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P03AtanH0 = N3.frac (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80875ec765b5362c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P03AtanH1 = N3.frac (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21d4e5d44c33ebe9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17576274185722797527761 : Int) * (2445765189568724018563538638748579060316533603408510932800522008654654949001129860247120109212371707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42987439565756188283371972184911717641856319725922481708129037280415715672236904741256635095526123363827214385734983458027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH1) = N3.frac (-42987439565756188283371972184911717641856319725922481708129037280415715672236904741256635095526123363827214385734983458027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42987439565756188283371972184911717641856319725922481708129037280415715672236904741256635095526123363827214385734983458027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH1)) = N3.frac (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P03AtanDown ^ 2)) * q11EdgeS003G006082P03AtanH1)) = q11EdgeS003G006082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P03AtanDown ^ 2) 0 5 q11EdgeS003G006082P03AtanH1 q11EdgeS003G006082P03AtanH0 q11EdgeS003G006082P03AtanH1_exact hBridge33
theorem q11EdgeS003G006082P03AtanP0_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee512391a9833e12 : q11EdgeS003G006082P03AtanP1 = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanP1_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP1 = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee512391a9833e12
  have hBridge2 : q11EdgeS003G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge10 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17576274185722797527761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03AtanP0 * (q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17576274185722797527761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17576274185722797527761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P03AtanP0 * (q11EdgeS003G006082P03AtanDown ^ 2)) = q11EdgeS003G006082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03AtanDown ^ 2) 0 q11EdgeS003G006082P03AtanP0 q11EdgeS003G006082P03AtanP1 q11EdgeS003G006082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6dd7f17552637b75 : q11EdgeS003G006082P03AtanP2 = N3.frac (308925414251705589281857406565707413565673121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanP2_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP2 = N3.frac (308925414251705589281857406565707413565673121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dd7f17552637b75
  have hBridge2 : q11EdgeS003G006082P03AtanP1 = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee512391a9833e12
  have hBridge3 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge10 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17576274185722797527761 : Int) * (17576274185722797527761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (308925414251705589281857406565707413565673121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03AtanP1 * (q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (308925414251705589281857406565707413565673121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (308925414251705589281857406565707413565673121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (308925414251705589281857406565707413565673121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P03AtanP1 * (q11EdgeS003G006082P03AtanDown ^ 2)) = q11EdgeS003G006082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03AtanDown ^ 2) 1 q11EdgeS003G006082P03AtanP1 q11EdgeS003G006082P03AtanP2 q11EdgeS003G006082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fce82c522a4fb0ac : q11EdgeS003G006082P03AtanP3 = N3.frac (5429757783825974566798598619582444912193279646708019510672649012081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanP3_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP3 = N3.frac (5429757783825974566798598619582444912193279646708019510672649012081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fce82c522a4fb0ac
  have hBridge2 : q11EdgeS003G006082P03AtanP2 = N3.frac (308925414251705589281857406565707413565673121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dd7f17552637b75
  have hBridge3 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge10 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (308925414251705589281857406565707413565673121 : Int) * (17576274185722797527761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5429757783825974566798598619582444912193279646708019510672649012081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03AtanP2 * (q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (5429757783825974566798598619582444912193279646708019510672649012081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5429757783825974566798598619582444912193279646708019510672649012081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5429757783825974566798598619582444912193279646708019510672649012081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P03AtanP2 * (q11EdgeS003G006082P03AtanDown ^ 2)) = q11EdgeS003G006082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03AtanDown ^ 2) 2 q11EdgeS003G006082P03AtanP2 q11EdgeS003G006082P03AtanP3 q11EdgeS003G006082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b2b82af5d381226 : q11EdgeS003G006082P03AtanP4 = N3.frac (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanP4_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP4 = N3.frac (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b2b82af5d381226
  have hBridge2 : q11EdgeS003G006082P03AtanP3 = N3.frac (5429757783825974566798598619582444912193279646708019510672649012081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fce82c522a4fb0ac
  have hBridge3 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge10 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5429757783825974566798598619582444912193279646708019510672649012081 : Int) * (17576274185722797527761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03AtanP3 * (q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P03AtanP3 * (q11EdgeS003G006082P03AtanDown ^ 2)) = q11EdgeS003G006082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03AtanDown ^ 2) 3 q11EdgeS003G006082P03AtanP3 q11EdgeS003G006082P03AtanP4 q11EdgeS003G006082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7b82798b31ef173 : q11EdgeS003G006082P03AtanP5 = N3.frac (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanP5_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP5 = N3.frac (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7b82798b31ef173
  have hBridge2 : q11EdgeS003G006082P03AtanP4 = N3.frac (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b2b82af5d381226
  have hBridge3 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge10 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95434911570587902813379227700282052024000871289569358810751088821131777089078025821880641 : Int) * (17576274185722797527761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03AtanP4 * (q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P03AtanP4 * (q11EdgeS003G006082P03AtanDown ^ 2)) = q11EdgeS003G006082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03AtanDown ^ 2) 4 q11EdgeS003G006082P03AtanP4 q11EdgeS003G006082P03AtanP5 q11EdgeS003G006082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_81f2ddd01bc88a86 : q11EdgeS003G006082P03AtanP6 = N3.frac (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanP6_exact : (q11EdgeS003G006082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P03AtanP6 = N3.frac (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_81f2ddd01bc88a86
  have hBridge2 : q11EdgeS003G006082P03AtanP5 = N3.frac (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7b82798b31ef173
  have hBridge3 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132575541431 : Int) * (-132575541431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17576274185722797527761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P03AtanDown ^ 2) = (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanDown) := pow_two q11EdgeS003G006082P03AtanDown
  have hBridge10 : (q11EdgeS003G006082P03AtanDown ^ 2) = N3.frac (17576274185722797527761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1677390172654862079637396782238548590544188871149713397036617359402249366201389523117866256698438432454425974801 : Int) * (17576274185722797527761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P03AtanP5 * (q11EdgeS003G006082P03AtanDown ^ 2)) = N3.frac (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P03AtanP5 * (q11EdgeS003G006082P03AtanDown ^ 2)) = q11EdgeS003G006082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P03AtanDown ^ 2) 5 q11EdgeS003G006082P03AtanP5 q11EdgeS003G006082P03AtanP6 q11EdgeS003G006082P03AtanP5_exact hBridge19
def q11EdgeS003G006082P03AtanSeries : QI := ⟨((-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879 : Rat) / (45045 * 2 ^ 520)), ((-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082P03AtanShifted : QI := ⟨((1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G006082P03AtanPositive : QI := ⟨((21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G006082P03AtanValue : QI := ⟨((1589690531669 : Rat) / 1099511627776), ((198711316459 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_200365b259544df9 : q11EdgeS003G006082P03AtanSeries.lo = N3.frac (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2ebaf12601518e8 : q11EdgeS003G006082P03AtanSeries.hi = N3.frac (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanSeries_exact : atser q11EdgeS003G006082P03AtanRatio = q11EdgeS003G006082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P03AtanRatio q11EdgeS003G006082P03AtanDown q11EdgeS003G006082P03AtanUp q11EdgeS003G006082P03AtanH0 q11EdgeS003G006082P03AtanP6 q11EdgeS003G006082P03AtanSeries
    q11EdgeS003G006082P03AtanDown_exact q11EdgeS003G006082P03AtanUp_exact q11EdgeS003G006082P03AtanH0_exact q11EdgeS003G006082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P03AtanDown = N3.frac (-132575541431) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P03AtanUp = N3.frac (-66287770715) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082P03AtanH0 = N3.frac (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80875ec765b5362c
  have hBridge7 : q11EdgeS003G006082P03AtanP6 = N3.frac (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_81f2ddd01bc88a86
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-132575541431 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132575541430 rfl
  have hBridge11 : q11EdgeS003G006082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-132575541431 : Int) * (8904508388005382074874387958805524426910574252427336990250105633132928294616117834650464514020151462561577276499835081089813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1180520020716694554718494164953389324931565368134682267467901722417541021453231304228080665581873870593727633609312028457689748013542403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanH0) = N3.frac (-1180520020716694554718494164953389324931565368134682267467901722417541021453231304228080665581873870593727633609312028457689748013542403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G006082P03AtanDown) = N3.frac (132575541431) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-132575541431) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (132575541431 : Int) * (29482269591018758754951722481339805597373801354351209628175415414866390617064176036938806898843907237111668154975604094073545283950561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) = N3.frac (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) / (13 : Rat)) = N3.frac (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1180520020716694554718494164953389324931565368134682267467901722417541021453231304228080665581873870593727633609312028457689748013542403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanH0) - (((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) / (13 : Rat))) = N3.frac (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1180520020716694554718494164953389324931565368134682267467901722417541021453231304228080665581873870593727633609312028457689748013542403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3908627853644018876815296060229679521364116106247752704185135891269255222582021325771058180429389049915618702253491529368100524353442259211192791 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18553094736999773313197626809406058468271165262845811502900667681470343812343612293377559553469683986338544672545909368650232012859769748090754968591826962731249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanH0) + (((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) / (13 : Rat))) = N3.frac (-18553094736999773313197626809406058468271165262845811502900667681470343812343612293377559553469683986338544672545909368650232012859769748090754968591826962731249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66287770715 : Int) * 1099511627776 - (-132575541431 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G006082P03AtanUp - q11EdgeS003G006082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18553094736999773313197626809406058468271165262845811502900667681470343812343612293377559553469683986338544672545909368650232012859769748090754968591826962731249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanH0) + (((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P03AtanUp - q11EdgeS003G006082P03AtanDown)) = N3.frac (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G006082P03AtanSeries.lo = N3.frac (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_200365b259544df9
  have hBridge53 : q11EdgeS003G006082P03AtanSeries.hi = N3.frac (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2ebaf12601518e8
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanH0) - (((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) / (13 : Rat))) = q11EdgeS003G006082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G006082P03AtanDown * q11EdgeS003G006082P03AtanH0) + (((-q11EdgeS003G006082P03AtanDown) * q11EdgeS003G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P03AtanUp - q11EdgeS003G006082P03AtanDown)) = q11EdgeS003G006082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_25cb73fbadba23e0 : q11EdgeS003G006082P03AtanShifted.lo = N3.frac (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98f97c33272cc4b8 : q11EdgeS003G006082P03AtanShifted.hi = N3.frac (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanShifted_exact : atanS q11EdgeS003G006082P03AtanReduced = q11EdgeS003G006082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P03AtanReduced q11EdgeS003G006082P03AtanRatio q11EdgeS003G006082P03AtanIndex q11EdgeS003G006082P03AtanSeries q11EdgeS003G006082P03AtanShifted
    q11EdgeS003G006082P03AtanIndex_exact q11EdgeS003G006082P03AtanRatio_exact q11EdgeS003G006082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082P03AtanSeries.lo = N3.frac (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_200365b259544df9
  have hBridge9 : q11EdgeS003G006082P03AtanSeries.hi = N3.frac (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2ebaf12601518e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18553094737026860104223379860222388469968556941928864827516964607710346804070108232070052961257277419528920338661824606256848709158290684724524323448160528772879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G006082P03AtanSeries.lo) = N3.frac (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18553094736859154149748642939343474421055132086603365899564324055979893087097287423402423211111364797926049676705014964537868251531444294026281427780205121753329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G006082P03AtanSeries.hi) = N3.frac (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082P03AtanShifted.lo = N3.frac (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25cb73fbadba23e0
  have hBridge21 : q11EdgeS003G006082P03AtanShifted.hi = N3.frac (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f97c33272cc4b8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G006082P03AtanSeries.lo) = q11EdgeS003G006082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G006082P03AtanSeries.hi) = q11EdgeS003G006082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ae1ea8990e70522f : q11EdgeS003G006082P03AtanPositive.lo = N3.frac (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dc9213d4a81bbb9 : q11EdgeS003G006082P03AtanPositive.hi = N3.frac (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P03AtanPositive_exact : atanP q11EdgeS003G006082P03AtanMagnitude = q11EdgeS003G006082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P03AtanMagnitude q11EdgeS003G006082P03AtanReduced q11EdgeS003G006082P03AtanShifted q11EdgeS003G006082P03AtanPositive
    q11EdgeS003G006082P03AtanReduced_exact q11EdgeS003G006082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P03AtanMagnitude = N3.frac (2217570559033323000951) (278606807262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (278606807262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278606807262499999999 rfl
  have hInt7 : (1 : Int) * 278606807262500000000 < (2217570559033323000951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938963751770823000950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P03AtanShifted.lo = N3.frac (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25cb73fbadba23e0
  have hBridge24 : q11EdgeS003G006082P03AtanShifted.hi = N3.frac (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f97c33272cc4b8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1842846452373045119312302325454008083442145498956369830403411199548115601800987004435999981008976661359743041160283953936609982557079211574948503996347437088669599419452066783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P03AtanShifted.hi) = N3.frac (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1842846452357051433133717107837021106482460690528547690146096301550697302208111102719134198953879077734833510428090497081986877510475470315514275517209764355354379816450159649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P03AtanShifted.lo) = N3.frac (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P03AtanPositive.lo = N3.frac (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae1ea8990e70522f
  have hBridge46 : q11EdgeS003G006082P03AtanPositive.hi = N3.frac (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc9213d4a81bbb9
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P03AtanShifted.hi) = q11EdgeS003G006082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P03AtanShifted.lo) = q11EdgeS003G006082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P03AtanValue_exact : atanI q11EdgeS003G006082P03AtanArgument = q11EdgeS003G006082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P03AtanArgument q11EdgeS003G006082P03AtanMagnitude q11EdgeS003G006082P03AtanPositive q11EdgeS003G006082P03AtanValue
    q11EdgeS003G006082P03AtanMagnitude_exact q11EdgeS003G006082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P03AtanArgument = N3.frac (2217570559033323000951) (278606807262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (278606807262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278606807262499999999 rfl
  have hInt7 : (0 : Int) * 278606807262500000000 ≤ (2217570559033323000951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217570559033323000951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P03AtanPositive.lo = N3.frac (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae1ea8990e70522f
  have hBridge10 : q11EdgeS003G006082P03AtanPositive.hi = N3.frac (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc9213d4a81bbb9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1589690531669 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12748433974492341397847432830850383039904137807699387684507076143483224311668283395290395521007295956558935811250702661193973708804982249674573875943340048072957197164899991552 rfl
  have hInt13 : (21318526526087451810660666302411390373487287314975556727484371127124501552383714648172605966690910690126933784837569140473619232902652883832155267982267507054815320312693945377 : Int) * 1099511627776 < ((1589690531669 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1996554018775829655626980158509537341255726288701597659720409824105810374236573137181294609874739319327233257401891678667045423305958503334144476583004143927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P03AtanPositive.lo) = N3.frac (1589690531669) 1099511627776 := root129_rdn_cert (1589690531669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1589690531672 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 843701993372173695762462023147276351443875588944102661772835334447589637053548959201478396600261243096828011235864170037434825525128153352392866498995341213317128443444330495 rfl
  have hInt17 : (21318526526103445496912976459994718205714344188350178469647485345603924778697727979727416922175532556414201766224172773707673183292519596790894592121959883553174131678327573471 : Int) * 1099511627776 ≤ (1589690531672 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13901285999895997357711950966212644029715988507456882682454650633141445048851307573270211734281774032789341057416730169823584306585812599656325486027348850786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G006082P03AtanPositive.hi) = N3.frac (1589690531672) 1099511627776 := root129_rup_cert (1589690531672 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P03AtanValue.lo = N3.frac (1589690531669) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082P03AtanValue.hi = N3.frac (198711316459) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589690531669 : Int) * 1099511627776 = (1589690531669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P03AtanPositive.lo) = q11EdgeS003G006082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589690531672 : Int) * 137438953472 = (198711316459 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P03AtanPositive.hi) = q11EdgeS003G006082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P03 : EV := ⟨⟨((-29791426415 : Rat) / 68719476736), ((-476662822631 : Rat) / 1099511627776)⟩, ⟨((1257117280849 : Rat) / 2199023255552), ((1257117280857 : Rat) / 2199023255552)⟩, ⟨((1589690531669 : Rat) / 1099511627776), ((198711316459 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G006082P03AtU_exact : edge q11EdgeS003G006082P03U q11EdgeS003G006082Y = q11EdgeS003G006082P03 := by
  refine q11Edge082_exact q11EdgeS003G006082P03U q11EdgeS003G006082Y q11EdgeS003G006082P03LogArgument q11EdgeS003G006082P03AtanArgument q11EdgeS003G006082P03LogValue q11EdgeS003G006082P03AtanValue q11EdgeS003G006082P03
    q11EdgeS003G006082P03LogArgument_exact q11EdgeS003G006082P03AtanArgument_exact q11EdgeS003G006082P03LogValue_exact q11EdgeS003G006082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P03U = N3.frac (2217570559033323000951) (1261841384115940401250) := rfl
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
  have hInt17 : 0 < (1261841384115940401250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261841384115940401249 rfl
  have hInt18 : (0 : Int) * 1261841384115940401250 ≤ (2217570559033323000951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217570559033323000951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P03LogValue.lo = N3.frac (1257117280849) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082P03LogValue.hi = N3.frac (1257117280857) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1257117280849 : Int) * (2199023255552 : Int) = (1257117280849 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) = N3.frac (1257117280849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1257117280857 : Int) * (2199023255552 : Int) = (1257117280857 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) = N3.frac (1257117280857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P03AtanValue.lo = N3.frac (1589690531669) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082P03AtanValue.hi = N3.frac (198711316459) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1257117280849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941905974703 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) - (1 : Rat)) = N3.frac (-941905974703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2774818548488877002574780170240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2217570559033323000951 : Int) * (-941905974703 : Int) * (2774818548488877002574780170240000 : Int) = (-2088742958878958702667780650942553 : Int) * 1261841384115940401250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2088742958878958702667780650942553) (2774818548488877002574780170240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1589690531669 : Int) * (8671307964027740633046188032 : Int) = (2768116272273288971538203125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.lo) = N3.frac (2768116272273288971538203125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2774818548488877002574780170240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2774818548488877002574780170240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2088742958878958702667780650942553 : Int) * 8671307964027740633046188032 + (2768116272273288971538203125 : Int) * 2774818548488877002574780170240000) * (2774818548488877002574780170240000 : Int) = (-1202945751751506231775555650942553 : Int) * 2774818548488877002574780170240000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.lo)) = N3.frac (-1202945751751506231775555650942553) (2774818548488877002574780170240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1257117280857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941905974695 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) - (1 : Rat)) = N3.frac (-941905974695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261841384115940401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (554963709697775400514956034048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2217570559033323000951 : Int) * (-941905974695 : Int) * (554963709697775400514956034048000 : Int) = (-417748591772243627639102813386989 : Int) * 1261841384115940401250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) - (1 : Rat))) = N3.frac (-417748591772243627639102813386989) (554963709697775400514956034048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083913495503467579130773504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (198711316459 : Int) * (1083913495503467579130773504 : Int) = (346014534034814106146796875 : Int) * 1009473107292752321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.hi) = N3.frac (346014534034814106146796875) (1083913495503467579130773504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (554963709697775400514956034048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083913495503467579130773504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (554963709697775400514956034048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-417748591772243627639102813386989 : Int) * 1083913495503467579130773504 + (346014534034814106146796875 : Int) * 554963709697775400514956034048000) * (554963709697775400514956034048000 : Int) = (-240589150346418805291942813386989 : Int) * 554963709697775400514956034048000 * 1083913495503467579130773504 := rfl
  have hBridge77 : ((q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.hi)) = N3.frac (-240589150346418805291942813386989) (554963709697775400514956034048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2774818548488877002574780170240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-476662822640 : Int) * 2774818548488877002574780170240000 ≤ (-1202945751751506231775555650942553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2013198731728135169376408538447872 rfl
  have hInt80 : (-1202945751751506231775555650942553 : Int) * 1099511627776 < ((-476662822640 : Int)+1) * 2774818548488877002574780170240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761619816760741833198371631792127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.lo))) = N3.frac (-476662822640) 1099511627776 := root129_rdn_cert (-476662822640 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (554963709697775400514956034048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-476662822631 : Int)-1) * 554963709697775400514956034048000 < (-240589150346418805291942813386989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231719161872003876066697764929535 rfl
  have hInt84 : (-240589150346418805291942813386989 : Int) * 1099511627776 ≤ (-476662822631 : Int) * 554963709697775400514956034048000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323244547825771524448258269118464 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.hi))) = N3.frac (-476662822631) 1099511627776 := root129_rup_cert (-476662822631 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P03.g.lo = N3.frac (-29791426415) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-476662822640 : Int) * 68719476736 = (-29791426415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.lo))) = q11EdgeS003G006082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P03.g.hi = N3.frac (-476662822631) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-476662822631 : Int) * 1099511627776 = (-476662822631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P03AtanValue.hi))) = q11EdgeS003G006082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P03.l.lo = N3.frac (1257117280849) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1257117280849 : Int) * 2199023255552 = (1257117280849 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.lo) = q11EdgeS003G006082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P03.l.hi = N3.frac (1257117280857) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1257117280857 : Int) * 2199023255552 = (1257117280857 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P03LogValue.hi) = q11EdgeS003G006082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P03.a.lo = N3.frac (1589690531669) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1589690531669 : Int) * 1099511627776 = (1589690531669 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082P03AtanValue.lo = q11EdgeS003G006082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P03.a.hi = N3.frac (198711316459) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (198711316459 : Int) * 137438953472 = (198711316459 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G006082P03AtanValue.hi = q11EdgeS003G006082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P03_exact : edge (q11EdgeS003G006082X - pinnedEdge 3) q11EdgeS003G006082Y = q11EdgeS003G006082P03 := by
  rw [q11EdgeS003G006082P03U_exact]
  exact q11EdgeS003G006082P03AtU_exact

end Li2Lean.P0.Q11Data
end
