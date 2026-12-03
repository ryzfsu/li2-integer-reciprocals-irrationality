/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G027.Coordinates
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
def q11EdgeS003G027082P07U : Rat := ((19443616033084763 : Rat) / 16078465312825625)
def q11EdgeS003G027082P07LogArgument : Rat := ((415210727051231794017180042766169 : Rat) / 258517046815736823191121656640625)
def q11EdgeS003G027082P07AtanArgument : Rat := ((19443616033084763 : Rat) / 6095615031250000)
theorem q11EdgeS003G027082P07U_exact : q11EdgeS003G027082X - pinnedEdge 7 = q11EdgeS003G027082P07U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (36 : Int) * 128627722502605000) * (16078465312825625 : Int) = (19443616033084763 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 7) = N3.frac (19443616033084763) (16078465312825625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P07U = N3.frac (19443616033084763) (16078465312825625) := rfl
  have hInt9 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19443616033084763 : Int) * 16078465312825625 = (19443616033084763 : Int) * 16078465312825625 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 7) = q11EdgeS003G027082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P07LogArgument_exact : q11EdgeS003G027082P07U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P07LogArgument := by
  have hBridge1 : q11EdgeS003G027082P07U = N3.frac (19443616033084763) (16078465312825625) := rfl
  have hInt2 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19443616033084763 : Int) * (19443616033084763 : Int) * (258517046815736823191121656640625 : Int) = (378054204442030855540617542766169 : Int) * 16078465312825625 * 16078465312825625 := rfl
  have hBridge6 : (q11EdgeS003G027082P07U * q11EdgeS003G027082P07U) = N3.frac (378054204442030855540617542766169) (258517046815736823191121656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07U ^ 2) = (q11EdgeS003G027082P07U * q11EdgeS003G027082P07U) := pow_two q11EdgeS003G027082P07U
  have hBridge8 : (q11EdgeS003G027082P07U ^ 2) = N3.frac (378054204442030855540617542766169) (258517046815736823191121656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt10 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9752984050000 : Int) * (9752984050000 : Int) * (661803639848286267369271441 : Int) = (95120697879554402500000000 : Int) * 25725544500521 * 25725544500521 := rfl
  have hBridge14 : (q11EdgeS003G027082Y * q11EdgeS003G027082Y) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G027082Y ^ 2) = (q11EdgeS003G027082Y * q11EdgeS003G027082Y) := pow_two q11EdgeS003G027082Y
  have hBridge16 : (q11EdgeS003G027082Y ^ 2) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := hBridge15.trans hBridge14
  have hInt17 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((378054204442030855540617542766169 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 258517046815736823191121656640625) * (258517046815736823191121656640625 : Int) = (415210727051231794017180042766169 : Int) * 258517046815736823191121656640625 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P07U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (415210727051231794017180042766169) (258517046815736823191121656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P07LogArgument = N3.frac (415210727051231794017180042766169) (258517046815736823191121656640625) := rfl
  have hInt23 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (415210727051231794017180042766169 : Int) * 258517046815736823191121656640625 = (415210727051231794017180042766169 : Int) * 258517046815736823191121656640625 := rfl
  have hBridge26 : ((q11EdgeS003G027082P07U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P07AtanArgument_exact : q11EdgeS003G027082P07U / q11EdgeS003G027082Y = q11EdgeS003G027082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P07U = N3.frac (19443616033084763) (16078465312825625) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6095615031250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19443616033084763 : Int) * 25725544500521 * (6095615031250000 : Int) = (19443616033084763 : Int) * 16078465312825625 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P07U / q11EdgeS003G027082Y) = N3.frac (19443616033084763) (6095615031250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P07AtanArgument = N3.frac (19443616033084763) (6095615031250000) := rfl
  have hInt10 : (6095615031250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6095615031250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19443616033084763 : Int) * 6095615031250000 = (19443616033084763 : Int) * 6095615031250000 := rfl
  have hBridge13 : (q11EdgeS003G027082P07U / q11EdgeS003G027082Y) = q11EdgeS003G027082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P07LogK : Int := 1
def q11EdgeS003G027082P07LogDown : Rat := ((882976631509 : Rat) / 1099511627776)
def q11EdgeS003G027082P07LogUp : Rat := ((441488315755 : Rat) / 549755813888)
def q11EdgeS003G027082P07LogY : Rat := ((-216534996267 : Rat) / 1982488259285)
theorem q11EdgeS003G027082P07LogK_exact : logRed q11EdgeS003G027082P07LogArgument = q11EdgeS003G027082P07LogK := by
  have hBridge1 : q11EdgeS003G027082P07LogArgument = N3.frac (415210727051231794017180042766169) (258517046815736823191121656640625) := rfl
  have hInt2 : (258517046815736823191121656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-107479649397842133855603391695571 : Int) * 415210727051231794017180042766169 + (172625766537933925996581758299164 : Int) * 258517046815736823191121656640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P07LogArgument.num = (415210727051231794017180042766169 : Int) ∧ q11EdgeS003G027082P07LogArgument.den = (258517046815736823191121656640625 : Nat) := N3.canonical hInt2 (-107479649397842133855603391695571) (172625766537933925996581758299164) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 415210727051231794017180042766169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (415210727051231794017180042766169 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 415210727051231794017180042766169 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 107 ≤ 258517046815736823191121656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (258517046815736823191121656640625 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 258517046815736823191121656640625 = 107 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (517034093631473646382243313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (415210727051231794017180042766169 : Int) * 1 * (517034093631473646382243313281250 : Int) = (415210727051231794017180042766169 : Int) * 258517046815736823191121656640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P07LogArgument / pow2z (1 : Int)) = N3.frac (415210727051231794017180042766169) (517034093631473646382243313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (517034093631473646382243313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517034093631473646382243313281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (415210727051231794017180042766169 : Int) * 3 ≤ (4 : Int) * 517034093631473646382243313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822504193372199203477433124826493 rfl
  have hBridge42 : (q11EdgeS003G027082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (517034093631473646382243313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517034093631473646382243313281249 rfl
  have hInt45 : (2 : Int) * 517034093631473646382243313281250 ≤ (415210727051231794017180042766169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211563993890748089287053501736007 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 107 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 415210727051231794017180042766169 : Int) - (Nat.log2 258517046815736823191121656640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G027082P07LogDown_exact : rdn (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK) = q11EdgeS003G027082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogArgument = N3.frac (415210727051231794017180042766169) (258517046815736823191121656640625) := rfl
  have hInt10 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517034093631473646382243313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415210727051231794017180042766169 : Int) * 1 * (517034093631473646382243313281250 : Int) = (415210727051231794017180042766169 : Int) * 258517046815736823191121656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK) = N3.frac (415210727051231794017180042766169) (517034093631473646382243313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (517034093631473646382243313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (882976631509 : Int) * 517034093631473646382243313281250 ≤ (415210727051231794017180042766169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128796879415741939174244004603894 rfl
  have hInt18 : (415210727051231794017180042766169 : Int) * 1099511627776 < ((882976631509 : Int)+1) * 517034093631473646382243313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388237214215731707207999308677355 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK)) = N3.frac (882976631509) 1099511627776 := root129_rdn_cert (882976631509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P07LogDown = N3.frac (882976631509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (882976631509 : Int) * 1099511627776 = (882976631509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK)) = q11EdgeS003G027082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P07LogUp_exact : rup (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK) = q11EdgeS003G027082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogArgument = N3.frac (415210727051231794017180042766169) (258517046815736823191121656640625) := rfl
  have hInt10 : (258517046815736823191121656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517034093631473646382243313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415210727051231794017180042766169 : Int) * 1 * (517034093631473646382243313281250 : Int) = (415210727051231794017180042766169 : Int) * 258517046815736823191121656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK) = N3.frac (415210727051231794017180042766169) (517034093631473646382243313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (517034093631473646382243313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((882976631510 : Int)-1) * 517034093631473646382243313281250 < (415210727051231794017180042766169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128796879415741939174244004603893 rfl
  have hInt18 : (415210727051231794017180042766169 : Int) * 1099511627776 ≤ (882976631510 : Int) * 517034093631473646382243313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388237214215731707207999308677356 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK)) = N3.frac (882976631510) 1099511627776 := root129_rup_cert (882976631510 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P07LogUp = N3.frac (441488315755) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (882976631510 : Int) * 549755813888 = (441488315755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P07LogArgument / pow2z q11EdgeS003G027082P07LogK)) = q11EdgeS003G027082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P07LogY_exact : logCoordinate q11EdgeS003G027082P07LogDown = q11EdgeS003G027082P07LogY := by
  have hBridge1 : q11EdgeS003G027082P07LogDown = N3.frac (882976631509) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((882976631509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-216534996267 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P07LogDown - (1 : Rat)) = N3.frac (-216534996267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((882976631509 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1982488259285 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P07LogDown + (1 : Rat)) = N3.frac (1982488259285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-216534996267 : Int) * 1099511627776 * (1982488259285 : Int) = (-216534996267 : Int) * 1099511627776 * (1982488259285 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P07LogDown - (1 : Rat)) / (q11EdgeS003G027082P07LogDown + (1 : Rat))) = N3.frac (-216534996267) (1982488259285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P07LogDown = ((q11EdgeS003G027082P07LogDown - (1 : Rat)) / (q11EdgeS003G027082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P07LogDown = N3.frac (-216534996267) (1982488259285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt23 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-216534996267 : Int) * 1982488259285 = (-216534996267 : Int) * 1982488259285 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P07LogDown = q11EdgeS003G027082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P07LogH0 : Rat := ((72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068 : Rat) / 72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125)
def q11EdgeS003G027082P07LogH1 : Rat := ((18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861 : Rat) / 55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375)
def q11EdgeS003G027082P07LogH2 : Rat := ((942983140623292125448937374948253032882091785460745536818421361612812221408 : Rat) / 4674707794178947381341420392985999764931753898521630537025785856849052703125)
def q11EdgeS003G027082P07LogH3 : Rat := ((171508358261114012839719369005640645043257782019847 : Rat) / 1189414479739463667602251072910804790120915957048125)
def q11EdgeS003G027082P07LogH4 : Rat := ((43654843321706710611241076 : Rat) / 389095710122084069482411275)
def q11EdgeS003G027082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P07LogP1 : Rat := ((46887404608349703935289 : Rat) / 3930259698202869388711225)
def q11EdgeS003G027082P07LogP2 : Rat := ((2198428710907093053477932677665780613099513521 : Rat) / 15446941295317709968860403544296166105466441000625)
def q11EdgeS003G027082P07LogP3 : Rat := ((103078616470913533867182544814764848988059128066186727790065164542569 : Rat) / 60710490833492823134304160947870126817295505175605591389945270868169515625)
def q11EdgeS003G027082P07LogP4 : Rat := ((4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441 : Rat) / 238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625)
def q11EdgeS003G027082P07LogP5 : Rat := ((226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449 : Rat) / 937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625)
def q11EdgeS003G027082P07LogP6 : Rat := ((10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761 : Rat) / 3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625)
theorem q11EdgeS003G027082P07LogH6_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 6 0 = q11EdgeS003G027082P07LogH6 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P07LogH5_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 5 1 = q11EdgeS003G027082P07LogH5 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46887404608349703935289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3930259698202869388711225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH6)) = q11EdgeS003G027082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 5 0 q11EdgeS003G027082P07LogH6 q11EdgeS003G027082P07LogH5 q11EdgeS003G027082P07LogH6_exact hBridge32
theorem q11EdgeS003G027082P07LogH4_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 4 2 = q11EdgeS003G027082P07LogH4 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH4 = N3.frac (43654843321706710611241076) (389095710122084069482411275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43232856680231563275823475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46887404608349703935289 : Int) * (1 : Int) * (43232856680231563275823475 : Int) = (46887404608349703935289 : Int) * 3930259698202869388711225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH5) = N3.frac (46887404608349703935289) (43232856680231563275823475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43232856680231563275823475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (389095710122084069482411275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43232856680231563275823475 + (46887404608349703935289 : Int) * 9) * (389095710122084069482411275 : Int) = (43654843321706710611241076 : Int) * 9 * 43232856680231563275823475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH5)) = N3.frac (43654843321706710611241076) (389095710122084069482411275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389095710122084069482411275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389095710122084069482411275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43654843321706710611241076 : Int) * 389095710122084069482411275 = (43654843321706710611241076 : Int) * 389095710122084069482411275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH5)) = q11EdgeS003G027082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 4 1 q11EdgeS003G027082P07LogH5 q11EdgeS003G027082P07LogH4 q11EdgeS003G027082P07LogH5_exact hBridge32
theorem q11EdgeS003G027082P07LogH3_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 3 3 = q11EdgeS003G027082P07LogH3 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH3 = N3.frac (171508358261114012839719369005640645043257782019847) (1189414479739463667602251072910804790120915957048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P07LogH4 = N3.frac (43654843321706710611241076) (389095710122084069482411275) := rfl
  have hInt19 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (389095710122084069482411275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169916354248494809657464438987257827160130851006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46887404608349703935289 : Int) * (43654843321706710611241076 : Int) * (169916354248494809657464438987257827160130851006875 : Int) = (227429144659886168893561431197545411875275858996 : Int) * 3930259698202869388711225 * 389095710122084069482411275 := rfl
  have hBridge23 : ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH4) = N3.frac (227429144659886168893561431197545411875275858996) (169916354248494809657464438987257827160130851006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169916354248494809657464438987257827160130851006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1189414479739463667602251072910804790120915957048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169916354248494809657464438987257827160130851006875 + (227429144659886168893561431197545411875275858996 : Int) * 7) * (1189414479739463667602251072910804790120915957048125 : Int) = (171508358261114012839719369005640645043257782019847 : Int) * 7 * 169916354248494809657464438987257827160130851006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH4)) = N3.frac (171508358261114012839719369005640645043257782019847) (1189414479739463667602251072910804790120915957048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1189414479739463667602251072910804790120915957048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1189414479739463667602251072910804790120915957048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171508358261114012839719369005640645043257782019847 : Int) * 1189414479739463667602251072910804790120915957048125 = (171508358261114012839719369005640645043257782019847 : Int) * 1189414479739463667602251072910804790120915957048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH4)) = q11EdgeS003G027082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 3 2 q11EdgeS003G027082P07LogH4 q11EdgeS003G027082P07LogH3 q11EdgeS003G027082P07LogH4_exact hBridge32
theorem q11EdgeS003G027082P07LogH2_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 2 4 = q11EdgeS003G027082P07LogH2 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH2 = N3.frac (942983140623292125448937374948253032882091785460745536818421361612812221408) (4674707794178947381341420392985999764931753898521630537025785856849052703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P07LogH3 = N3.frac (171508358261114012839719369005640645043257782019847) (1189414479739463667602251072910804790120915957048125) := rfl
  have hInt19 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1189414479739463667602251072910804790120915957048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46887404608349703935289 : Int) * (171508358261114012839719369005640645043257782019847 : Int) * (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) = (8041581787502649180653296351053079895741005756419429413264190243001680783 : Int) * 3930259698202869388711225 * 1189414479739463667602251072910804790120915957048125 := rfl
  have hBridge23 : ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH3) = N3.frac (8041581787502649180653296351053079895741005756419429413264190243001680783) (4674707794178947381341420392985999764931753898521630537025785856849052703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4674707794178947381341420392985999764931753898521630537025785856849052703125 + (8041581787502649180653296351053079895741005756419429413264190243001680783 : Int) * 5) * (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) = (942983140623292125448937374948253032882091785460745536818421361612812221408 : Int) * 5 * 4674707794178947381341420392985999764931753898521630537025785856849052703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH3)) = N3.frac (942983140623292125448937374948253032882091785460745536818421361612812221408) (4674707794178947381341420392985999764931753898521630537025785856849052703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (942983140623292125448937374948253032882091785460745536818421361612812221408 : Int) * 4674707794178947381341420392985999764931753898521630537025785856849052703125 = (942983140623292125448937374948253032882091785460745536818421361612812221408 : Int) * 4674707794178947381341420392985999764931753898521630537025785856849052703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH3)) = q11EdgeS003G027082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 2 3 q11EdgeS003G027082P07LogH3 q11EdgeS003G027082P07LogH2 q11EdgeS003G027082P07LogH3_exact hBridge32
theorem q11EdgeS003G027082P07LogH1_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 1 5 = q11EdgeS003G027082P07LogH1 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH1 = N3.frac (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861) (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P07LogH2 = N3.frac (942983140623292125448937374948253032882091785460745536818421361612812221408) (4674707794178947381341420392985999764931753898521630537025785856849052703125) := rfl
  have hInt19 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4674707794178947381341420392985999764931753898521630537025785856849052703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18372815644336351005557503817280055179819087051695262738891826898236808304264333632550181946280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46887404608349703935289 : Int) * (942983140623292125448937374948253032882091785460745536818421361612812221408 : Int) * (18372815644336351005557503817280055179819087051695262738891826898236808304264333632550181946280078125 : Int) = (44214032053256624110091766079416281481348483310625704701045206438027450852668757601812571572466912 : Int) * 3930259698202869388711225 * 4674707794178947381341420392985999764931753898521630537025785856849052703125 := rfl
  have hBridge23 : ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH2) = N3.frac (44214032053256624110091766079416281481348483310625704701045206438027450852668757601812571572466912) (18372815644336351005557503817280055179819087051695262738891826898236808304264333632550181946280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18372815644336351005557503817280055179819087051695262738891826898236808304264333632550181946280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18372815644336351005557503817280055179819087051695262738891826898236808304264333632550181946280078125 + (44214032053256624110091766079416281481348483310625704701045206438027450852668757601812571572466912 : Int) * 3) * (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 : Int) = (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861 : Int) * 3 * 18372815644336351005557503817280055179819087051695262738891826898236808304264333632550181946280078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH2)) = N3.frac (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861) (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861 : Int) * 55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 = (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861 : Int) * 55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH2)) = q11EdgeS003G027082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 1 4 q11EdgeS003G027082P07LogH2 q11EdgeS003G027082P07LogH1 q11EdgeS003G027082P07LogH2_exact hBridge32
theorem q11EdgeS003G027082P07LogH0_exact : hsum (q11EdgeS003G027082P07LogY ^ 2) 0 6 = q11EdgeS003G027082P07LogH0 := by
  have hBridge1 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt2 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge6 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge8 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P07LogH0 = N3.frac (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068) (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P07LogH1 = N3.frac (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861) (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375) := rfl
  have hInt19 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46887404608349703935289 : Int) * (18505457740496120877887779115518304024263132501627139852994962517550890656822339905355619660997478861 : Int) * (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) = (289224294847119505884058746472691827398132427102500955805144632716186938267425507969577026477460210742031983317599763141943 : Int) * 3930259698202869388711225 * 55118446933009053016672511451840165539457261155085788216675480694710424912793000897650545838840234375 := rfl
  have hBridge23 : ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH1) = N3.frac (289224294847119505884058746472691827398132427102500955805144632716186938267425507969577026477460210742031983317599763141943) (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 + (289224294847119505884058746472691827398132427102500955805144632716186938267425507969577026477460210742031983317599763141943 : Int) * 1) * (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) = (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068 : Int) * 1 * 72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH1)) = N3.frac (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068) (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068 : Int) * 72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 = (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068 : Int) * 72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P07LogY ^ 2) * q11EdgeS003G027082P07LogH1)) = q11EdgeS003G027082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 0 5 q11EdgeS003G027082P07LogH1 q11EdgeS003G027082P07LogH0 q11EdgeS003G027082P07LogH1_exact hBridge32
theorem q11EdgeS003G027082P07LogP0_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P07LogP0 := by
  have hBridge1 : q11EdgeS003G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P07LogP1_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P07LogP1 := by
  have hBridge1 : q11EdgeS003G027082P07LogP1 = N3.frac (46887404608349703935289) (3930259698202869388711225) := rfl
  have hBridge2 : q11EdgeS003G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt4 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge8 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge10 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46887404608349703935289 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1 * 3930259698202869388711225 := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogP0 * (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46887404608349703935289 : Int) * 3930259698202869388711225 = (46887404608349703935289 : Int) * 3930259698202869388711225 := rfl
  have hBridge19 : (q11EdgeS003G027082P07LogP0 * (q11EdgeS003G027082P07LogY ^ 2)) = q11EdgeS003G027082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 0 q11EdgeS003G027082P07LogP0 q11EdgeS003G027082P07LogP1 q11EdgeS003G027082P07LogP0_exact hBridge19
theorem q11EdgeS003G027082P07LogP2_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P07LogP2 := by
  have hBridge1 : q11EdgeS003G027082P07LogP2 = N3.frac (2198428710907093053477932677665780613099513521) (15446941295317709968860403544296166105466441000625) := rfl
  have hBridge2 : q11EdgeS003G027082P07LogP1 = N3.frac (46887404608349703935289) (3930259698202869388711225) := rfl
  have hBridge3 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt4 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge8 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge10 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge9.trans hBridge8
  have hInt11 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15446941295317709968860403544296166105466441000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46887404608349703935289 : Int) * (46887404608349703935289 : Int) * (15446941295317709968860403544296166105466441000625 : Int) = (2198428710907093053477932677665780613099513521 : Int) * 3930259698202869388711225 * 3930259698202869388711225 := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogP1 * (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (2198428710907093053477932677665780613099513521) (15446941295317709968860403544296166105466441000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15446941295317709968860403544296166105466441000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15446941295317709968860403544296166105466441000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2198428710907093053477932677665780613099513521 : Int) * 15446941295317709968860403544296166105466441000625 = (2198428710907093053477932677665780613099513521 : Int) * 15446941295317709968860403544296166105466441000625 := rfl
  have hBridge19 : (q11EdgeS003G027082P07LogP1 * (q11EdgeS003G027082P07LogY ^ 2)) = q11EdgeS003G027082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 1 q11EdgeS003G027082P07LogP1 q11EdgeS003G027082P07LogP2 q11EdgeS003G027082P07LogP1_exact hBridge19
theorem q11EdgeS003G027082P07LogP3_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P07LogP3 := by
  have hBridge1 : q11EdgeS003G027082P07LogP3 = N3.frac (103078616470913533867182544814764848988059128066186727790065164542569) (60710490833492823134304160947870126817295505175605591389945270868169515625) := rfl
  have hBridge2 : q11EdgeS003G027082P07LogP2 = N3.frac (2198428710907093053477932677665780613099513521) (15446941295317709968860403544296166105466441000625) := rfl
  have hBridge3 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt4 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge8 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge10 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge9.trans hBridge8
  have hInt11 : (15446941295317709968860403544296166105466441000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60710490833492823134304160947870126817295505175605591389945270868169515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2198428710907093053477932677665780613099513521 : Int) * (46887404608349703935289 : Int) * (60710490833492823134304160947870126817295505175605591389945270868169515625 : Int) = (103078616470913533867182544814764848988059128066186727790065164542569 : Int) * 15446941295317709968860403544296166105466441000625 * 3930259698202869388711225 := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogP2 * (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (103078616470913533867182544814764848988059128066186727790065164542569) (60710490833492823134304160947870126817295505175605591389945270868169515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60710490833492823134304160947870126817295505175605591389945270868169515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60710490833492823134304160947870126817295505175605591389945270868169515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103078616470913533867182544814764848988059128066186727790065164542569 : Int) * 60710490833492823134304160947870126817295505175605591389945270868169515625 = (103078616470913533867182544814764848988059128066186727790065164542569 : Int) * 60710490833492823134304160947870126817295505175605591389945270868169515625 := rfl
  have hBridge19 : (q11EdgeS003G027082P07LogP2 * (q11EdgeS003G027082P07LogY ^ 2)) = q11EdgeS003G027082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 2 q11EdgeS003G027082P07LogP2 q11EdgeS003G027082P07LogP3 q11EdgeS003G027082P07LogP2_exact hBridge19
theorem q11EdgeS003G027082P07LogP4_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P07LogP4 := by
  have hBridge1 : q11EdgeS003G027082P07LogP4 = N3.frac (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441) (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625) := rfl
  have hBridge2 : q11EdgeS003G027082P07LogP3 = N3.frac (103078616470913533867182544814764848988059128066186727790065164542569) (60710490833492823134304160947870126817295505175605591389945270868169515625) := rfl
  have hBridge3 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt4 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge8 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge10 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge9.trans hBridge8
  have hInt11 : (60710490833492823134304160947870126817295505175605591389945270868169515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103078616470913533867182544814764848988059128066186727790065164542569 : Int) * (46887404608349703935289 : Int) * (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 : Int) = (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441 : Int) * 60710490833492823134304160947870126817295505175605591389945270868169515625 * 3930259698202869388711225 := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogP3 * (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441) (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441 : Int) * 238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 = (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441 : Int) * 238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 := rfl
  have hBridge19 : (q11EdgeS003G027082P07LogP3 * (q11EdgeS003G027082P07LogY ^ 2)) = q11EdgeS003G027082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 3 q11EdgeS003G027082P07LogP3 q11EdgeS003G027082P07LogP4 q11EdgeS003G027082P07LogP3_exact hBridge19
theorem q11EdgeS003G027082P07LogP5_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P07LogP5 := by
  have hBridge1 : q11EdgeS003G027082P07LogP5 = N3.frac (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449) (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625) := rfl
  have hBridge2 : q11EdgeS003G027082P07LogP4 = N3.frac (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441) (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625) := rfl
  have hBridge3 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt4 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge8 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge10 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge9.trans hBridge8
  have hInt11 : (238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4833088796940622923637722907723175401451800567509257796027306579757615549036239686861817441 : Int) * (46887404608349703935289 : Int) * (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 : Int) = (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449 : Int) * 238607995380991571500746802821818898439208922749289126479114635042036471483952384838314051250390625 * 3930259698202869388711225 := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogP4 * (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449) (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449 : Int) * 937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 = (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449 : Int) * 937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 := rfl
  have hBridge19 : (q11EdgeS003G027082P07LogP4 * (q11EdgeS003G027082P07LogY ^ 2)) = q11EdgeS003G027082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 4 q11EdgeS003G027082P07LogP4 q11EdgeS003G027082P07LogP5 q11EdgeS003G027082P07LogP4_exact hBridge19
theorem q11EdgeS003G027082P07LogP6_exact : (q11EdgeS003G027082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P07LogP6 := by
  have hBridge1 : q11EdgeS003G027082P07LogP6 = N3.frac (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761) (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625) := rfl
  have hBridge2 : q11EdgeS003G027082P07LogP5 = N3.frac (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449) (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625) := rfl
  have hBridge3 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hInt4 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge8 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge10 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge9.trans hBridge8
  have hInt11 : (937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226610989930237089744053115646269929346625142067845486130423449585766294798418755758022365512168386757872395575449 : Int) * (46887404608349703935289 : Int) * (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 : Int) = (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761 : Int) * 937791387914887586911623094491307967462415649893671027355202817433930219492433911432413223460980065630128541955246572265625 * 3930259698202869388711225 := rfl
  have hBridge15 : (q11EdgeS003G027082P07LogP5 * (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761) (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761 : Int) * 3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 = (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761 : Int) * 3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 := rfl
  have hBridge19 : (q11EdgeS003G027082P07LogP5 * (q11EdgeS003G027082P07LogY ^ 2)) = q11EdgeS003G027082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07LogY ^ 2) 5 q11EdgeS003G027082P07LogP5 q11EdgeS003G027082P07LogP6 q11EdgeS003G027082P07LogP5_exact hBridge19
def q11EdgeS003G027082P07LogPositive : QI := ⟨((520975580787 : Rat) / 1099511627776), ((520975580791 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P07LogPositive_exact : logPos q11EdgeS003G027082P07LogArgument q11EdgeS003G027082P07LogK = q11EdgeS003G027082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P07LogArgument q11EdgeS003G027082P07LogK q11EdgeS003G027082P07LogDown q11EdgeS003G027082P07LogUp q11EdgeS003G027082P07LogY q11EdgeS003G027082P07LogH0 q11EdgeS003G027082P07LogP6 q11EdgeS003G027082P07LogPositive
    q11EdgeS003G027082P07LogDown_exact q11EdgeS003G027082P07LogUp_exact q11EdgeS003G027082P07LogY_exact q11EdgeS003G027082P07LogH0_exact q11EdgeS003G027082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P07LogDown = N3.frac (882976631509) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P07LogUp = N3.frac (441488315755) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082P07LogY = N3.frac (-216534996267) (1982488259285) := rfl
  have hBridge7 : q11EdgeS003G027082P07LogH0 = N3.frac (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068) (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125) := rfl
  have hBridge8 : q11EdgeS003G027082P07LogP6 = N3.frac (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761) (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (882976631509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882976631508 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1982488259285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1982488259284 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-216534996267 : Int) * 1 < (0 : Int) * 1982488259285 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216534996266 rfl
  have hBridge16 : q11EdgeS003G027082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082P07LogY) = N3.frac (216534996267) (1982488259285) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-216534996267) (1982488259285))
  have hInt18 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-216534996267 : Int) * (72499161164293463698079037022303405322004137468915170062155761575128813839184836688265395232972925264261929713871585827595068 : Int) * (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) = (-15698605592070916535556044296695422667141553839790101177948567990643059744712026550616551999477071967409026939103400215295668154967611156 : Int) * 1982488259285 * 72209936869446344192194978275830713494606005041812669106350616942412626900917411180295818206495465053519897730553986064453125 := rfl
  have hBridge22 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0) = N3.frac (-15698605592070916535556044296695422667141553839790101177948567990643059744712026550616551999477071967409026939103400215295668154967611156) (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15698605592070916535556044296695422667141553839790101177948567990643059744712026550616551999477071967409026939103400215295668154967611156 : Int) * (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) = (-31397211184141833071112088593390845334283107679580202355897135981286119489424053101233103998954143934818053878206800430591336309935222312 : Int) * 1 * 143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) = N3.frac (-31397211184141833071112088593390845334283107679580202355897135981286119489424053101233103998954143934818053878206800430591336309935222312) (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7306983256284342239909834599092497458182589178508199626594017293663351319967274405744845511878542450148162157341693939224915995790360439151964190319161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216534996267 : Int) * (10625201173557686875156165457005955619585328128227011895755850808628318610970574970053987923545431646794674379445152787002628227013119761 : Int) * (7306983256284342239909834599092497458182589178508199626594017293663351319967274405744845511878542450148162157341693939224915995790360439151964190319161376953125 : Int) = (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * 1982488259285 * 3685763697243616102644169056760557227091164512559777909138417040965135150034808295923897901652204210192643545656827281473811856037995360547119140625 := rfl
  have hBridge32 : ((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) = N3.frac (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187) (7306983256284342239909834599092497458182589178508199626594017293663351319967274405744845511878542450148162157341693939224915995790360439151964190319161376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1982488259285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-216534996267 : Int) * (-216534996267 : Int) * (3930259698202869388711225 : Int) = (46887404608349703935289 : Int) * 1982488259285 * 1982488259285 := rfl
  have hBridge37 : (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) = N3.frac (46887404608349703935289) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082P07LogY ^ 2) = (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogY) := pow_two q11EdgeS003G027082P07LogY
  have hBridge39 : (q11EdgeS003G027082P07LogY ^ 2) = N3.frac (46887404608349703935289) (3930259698202869388711225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3930259698202869388711225 - (46887404608349703935289 : Int) * 1) * (3930259698202869388711225 : Int) = (3883372293594519684775936 : Int) * 1 * 3930259698202869388711225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2)) = N3.frac (3883372293594519684775936) (3930259698202869388711225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7306983256284342239909834599092497458182589178508199626594017293663351319967274405744845511878542450148162157341693939224915995790360439151964190319161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3930259698202869388711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7219812049618152054558876393339769057928162781220628022742294724051747368986995090854874148242828457747446964494020699372874751324694854946183027097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3883372293594519684775936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * 3930259698202869388711225 * (7219812049618152054558876393339769057928162781220628022742294724051747368986995090854874148242828457747446964494020699372874751324694854946183027097600000000000 : Int) = (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * 7306983256284342239909834599092497458182589178508199626594017293663351319967274405744845511878542450148162157341693939224915995790360439151964190319161376953125 * (3883372293594519684775936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))) = N3.frac (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187) (7219812049618152054558876393339769057928162781220628022742294724051747368986995090854874148242828457747446964494020699372874751324694854946183027097600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7219812049618152054558876393339769057928162781220628022742294724051747368986995090854874148242828457747446964494020699372874751324694854946183027097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * (3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 : Int) = (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * 1 * 7219812049618152054558876393339769057928162781220628022742294724051747368986995090854874148242828457747446964494020699372874751324694854946183027097600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2)))) = N3.frac (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187) (3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G027082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G027082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((441488315755 : Int) * 1099511627776 - (882976631509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G027082P07LogUp - q11EdgeS003G027082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (882976631509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (882976631509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (882976631509 : Int) = (1 : Int) * 1099511627776 * (882976631509 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082P07LogUp - q11EdgeS003G027082P07LogDown) / q11EdgeS003G027082P07LogDown) = N3.frac (1) (882976631509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7941793254579967260014764032673745963720979059342690825016524196456922105885694599940361563067111303522191660943422769310162226457164340440801329807360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31397211184141833071112088593390845334283107679580202355897135981286119489424053101233103998954143934818053878206800430591336309935222312 : Int) * 3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 - (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * 143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625) * (7941793254579967260014764032673745963720979059342690825016524196456922105885694599940361563067111303522191660943422769310162226457164340440801329807360000000000 : Int) = (-1741815142985524110324013625998736945343754641862976463161027585253225150560453548159757628851139473191163595070131807993138543091065547051903972609302036334869 : Int) * 143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 * 3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) = N3.frac (-1741815142985524110324013625998736945343754641862976463161027585253225150560453548159757628851139473191163595070131807993138543091065547051903972609302036334869) (7941793254579967260014764032673745963720979059342690825016524196456922105885694599940361563067111303522191660943422769310162226457164340440801329807360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7941793254579967260014764032673745963720979059342690825016524196456922105885694599940361563067111303522191660943422769310162226457164340440801329807360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1741815142985524110324013625998736945343754641862976463161027585253225150560453548159757628851139473191163595070131807993138543091065547051903972609302036334869 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7941793254579967260014764032673745963720979059342690825016524196456922105885694599940361563067111303522191660943422769310162226457164340440801329807360000000000) * (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 : Int) = (183741038086746687583455568427402083384256234444710000578558116873725636910977324698328352361659797986808350611300275176510398740852593059434567206614390512711829111519 : Int) * 7941793254579967260014764032673745963720979059342690825016524196456922105885694599940361563067111303522191660943422769310162226457164340440801329807360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogK : Rat) * L2.lo)) = N3.frac (183741038086746687583455568427402083384256234444710000578558116873725636910977324698328352361659797986808350611300275176510398740852593059434567206614390512711829111519) (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31397211184141833071112088593390845334283107679580202355897135981286119489424053101233103998954143934818053878206800430591336309935222312 : Int) * 3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 + (2300727896452437746621095182274818949083676698333606118176057747989741901817000076387483911813373123043588479268636700264858749255474716008158932187 : Int) * 143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625) * (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 : Int) = (-8709075714877004537898114499568020632708727192435041428441798591666252482346493418958814142575172719895923766643700093421782708049500842775899419294330685166231 : Int) * 143155352047388425199291591965370021783261018172251132017708731121049437793003922660373253927560005194199211413957193791635823596728515625 * 3609906024809076027279438196669884528964081390610314011371147362025873684493497545427437074121414228873723482247010349686437375662347427473091513548800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) = N3.frac (-8709075714877004537898114499568020632708727192435041428441798591666252482346493418958814142575172719895923766643700093421782708049500842775899419294330685166231) (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (882976631509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8709075714877004537898114499568020632708727192435041428441798591666252482346493418958814142575172719895923766643700093421782708049500842775899419294330685166231 : Int) * 882976631509 + (1 : Int) * 39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000) * (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 : Int) = (-8709075714832032830996837247659273685427608793671308314053210317803666882857135539917341172304012660228030827643988953440475384417664675411147030379130685166231 : Int) * 39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 * 882976631509 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogUp - q11EdgeS003G027082P07LogDown) / q11EdgeS003G027082P07LogDown)) = N3.frac (-8709075714832032830996837247659273685427608793671308314053210317803666882857135539917341172304012660228030827643988953440475384417664675411147030379130685166231) (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8709075714832032830996837247659273685427608793671308314053210317803666882857135539917341172304012660228030827643988953440475384417664675411147030379130685166231 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000) * (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 : Int) = (183741038087680161418054590386457853673233170341262175691551598355748804138225516318091356096826918872818984942569861534350518753961774443174055915595497135859465895201 : Int) * 39708966272899836300073820163368729818604895296713454125082620982284610529428472999701807815335556517610958304717113846550811132285821702204006649036800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogUp - q11EdgeS003G027082P07LogDown) / q11EdgeS003G027082P07LogDown)) + ((q11EdgeS003G027082P07LogK : Rat) * L2.hi)) = N3.frac (183741038087680161418054590386457853673233170341262175691551598355748804138225516318091356096826918872818984942569861534350518753961774443174055915595497135859465895201) (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (520975580787 : Int) * 387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 ≤ (183741038086746687583455568427402083384256234444710000578558116873725636910977324698328352361659797986808350611300275176510398740852593059434567206614390512711829111519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274662423583003730529380859656059080002258388749858227648915091264402891125735823875880973804116061482450102589248200385586554856634556432863352593914446416599521951744 rfl
  have hInt115 : (183741038086746687583455568427402083384256234444710000578558116873725636910977324698328352361659797986808350611300275176510398740852593059434567206614390512711829111519 : Int) * 1099511627776 < ((520975580787 : Int)+1) * 387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113120450175783733338527540376838672132555041882109097791344879265720258575714107761831993142520232634844412105254864522136210107094171127722649838085553583400478048255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogK : Rat) * L2.lo))) = N3.frac (520975580787) 1099511627776 := root129_rdn_cert (520975580787 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((520975580791 : Int)-1) * 387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 < (183741038087680161418054590386457853673233170341262175691551598355748804138225516318091356096826918872818984942569861534350518753961774443174055915595497135859465895201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137679137672916561384634073955934520936706101454815803704740659448749111019368317159511173737127079551098671496732580835288742011689702092894638944787167210408536702975 rfl
  have hInt119 : (183741038087680161418054590386457853673233170341262175691551598355748804138225516318091356096826918872818984942569861534350518753961774443174055915595497135859465895201 : Int) * 1099511627776 ≤ (520975580791 : Int) * 387782873758787463867908400032897752134813430631967325440259970530123149701449931637712966946636294117294514694503064907722764963728727560586002432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250103736085870902483274326076963231198107329177151521735519311081374038682081614478201793209509214566195843197770484072434022952039025467691363487212832789591463297024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogUp - q11EdgeS003G027082P07LogDown) / q11EdgeS003G027082P07LogDown)) + ((q11EdgeS003G027082P07LogK : Rat) * L2.hi))) = N3.frac (520975580791) 1099511627776 := root129_rup_cert (520975580791 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082P07LogPositive.lo = N3.frac (520975580787) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G027082P07LogPositive.hi = N3.frac (520975580791) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (520975580787 : Int) * 1099511627776 = (520975580787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogK : Rat) * L2.lo))) = q11EdgeS003G027082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (520975580791 : Int) * 1099511627776 = (520975580791 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082P07LogY * q11EdgeS003G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P07LogY) * q11EdgeS003G027082P07LogP6) / ((1 : Rat) - (q11EdgeS003G027082P07LogY ^ 2))))) + ((q11EdgeS003G027082P07LogUp - q11EdgeS003G027082P07LogDown) / q11EdgeS003G027082P07LogDown)) + ((q11EdgeS003G027082P07LogK : Rat) * L2.hi))) = q11EdgeS003G027082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082P07LogValue : QI := ⟨((520975580787 : Rat) / 1099511627776), ((520975580791 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P07LogValue_exact : logI q11EdgeS003G027082P07LogArgument = q11EdgeS003G027082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P07LogArgument q11EdgeS003G027082P07LogK q11EdgeS003G027082P07LogPositive q11EdgeS003G027082P07LogValue q11EdgeS003G027082P07LogK_exact q11EdgeS003G027082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P07LogArgument = N3.frac (415210727051231794017180042766169) (258517046815736823191121656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (258517046815736823191121656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258517046815736823191121656640624 rfl
  have hInt7 : (0 : Int) * 258517046815736823191121656640625 < (415210727051231794017180042766169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415210727051231794017180042766168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P07LogPositive.lo = N3.frac (520975580787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082P07LogPositive.hi = N3.frac (520975580791) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082P07LogValue.lo = N3.frac (520975580787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082P07LogValue.hi = N3.frac (520975580791) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (520975580787 : Int) * 1099511627776 = (520975580787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082P07LogPositive.lo = q11EdgeS003G027082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (520975580791 : Int) * 1099511627776 = (520975580791 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082P07LogPositive.hi = q11EdgeS003G027082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P07AtanMagnitude : Rat := ((19443616033084763 : Rat) / 6095615031250000)
def q11EdgeS003G027082P07AtanReduced : Rat := ((6095615031250000 : Rat) / 19443616033084763)
def q11EdgeS003G027082P07AtanRatio : Rat := ((4938844091915237 : Rat) / 83870079163589052)
def q11EdgeS003G027082P07AtanDown : Rat := ((2023336481 : Rat) / 34359738368)
def q11EdgeS003G027082P07AtanUp : Rat := ((64746767393 : Rat) / 1099511627776)
def q11EdgeS003G027082P07AtanIndex : Nat := 1
theorem q11EdgeS003G027082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P07AtanArgument = q11EdgeS003G027082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P07AtanArgument = N3.frac (19443616033084763) (6095615031250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6095615031250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095615031249999 rfl
  have hInt5 : (0 : Int) * 6095615031250000 ≤ (19443616033084763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19443616033084763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P07AtanMagnitude = N3.frac (19443616033084763) (6095615031250000) := rfl
  have hInt8 : (6095615031250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6095615031250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19443616033084763 : Int) * 6095615031250000 = (19443616033084763 : Int) * 6095615031250000 := rfl
  have hBridge11 : q11EdgeS003G027082P07AtanArgument = q11EdgeS003G027082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P07AtanMagnitude = q11EdgeS003G027082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P07AtanMagnitude = N3.frac (19443616033084763) (6095615031250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6095615031250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095615031249999 rfl
  have hInt5 : (1 : Int) * 6095615031250000 < (19443616033084763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13348001001834762 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6095615031250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6095615031250000 * (19443616033084763 : Int) = (6095615031250000 : Int) * 1 * (19443616033084763 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P07AtanMagnitude) = N3.frac (6095615031250000) (19443616033084763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P07AtanReduced = N3.frac (6095615031250000) (19443616033084763) := rfl
  have hInt14 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6095615031250000 : Int) * 19443616033084763 = (6095615031250000 : Int) * 19443616033084763 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P07AtanMagnitude) = q11EdgeS003G027082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P07AtanIndex_exact : atIdx q11EdgeS003G027082P07AtanReduced = q11EdgeS003G027082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P07AtanReduced = N3.frac (6095615031250000) (19443616033084763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19443616033084763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19443616033084762 rfl
  have hInt12 : (1 : Int) * 19443616033084763 ≤ (6095615031250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29321304216915237 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19443616033084763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19443616033084762 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6095615031250000 : Int) * 8 < (3 : Int) * 19443616033084763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9565927849254288 rfl
  have hBridge25 : q11EdgeS003G027082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P07AtanIndex]
theorem q11EdgeS003G027082P07AtanRatio_exact : (q11EdgeS003G027082P07AtanReduced - (q11EdgeS003G027082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P07AtanReduced * ((q11EdgeS003G027082P07AtanIndex : Rat) / 4)) = q11EdgeS003G027082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P07AtanReduced = N3.frac (6095615031250000) (19443616033084763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77774464132339052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6095615031250000 : Int) * 4 - (1 : Int) * 19443616033084763) * (77774464132339052 : Int) = (4938844091915237 : Int) * 19443616033084763 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P07AtanReduced - ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4938844091915237) (77774464132339052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6095615031250000 : Int) * (1 : Int) * (19443616033084763 : Int) = (1523903757812500 : Int) * 19443616033084763 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P07AtanReduced * ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1523903757812500) (19443616033084763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19443616033084763 + (1523903757812500 : Int) * 1) * (19443616033084763 : Int) = (20967519790897263 : Int) * 1 * 19443616033084763 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P07AtanReduced * ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20967519790897263) (19443616033084763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (77774464132339052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19443616033084763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83870079163589052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20967519790897263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4938844091915237 : Int) * 19443616033084763 * (83870079163589052 : Int) = (4938844091915237 : Int) * 77774464132339052 * (20967519790897263 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P07AtanReduced - ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P07AtanReduced * ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4938844091915237) (83870079163589052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P07AtanRatio = N3.frac (4938844091915237) (83870079163589052) := rfl
  have hInt35 : (83870079163589052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (83870079163589052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4938844091915237 : Int) * 83870079163589052 = (4938844091915237 : Int) * 83870079163589052 := rfl
  have hBridge38 : ((q11EdgeS003G027082P07AtanReduced - ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P07AtanReduced * ((q11EdgeS003G027082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P07AtanDown_exact : rdn q11EdgeS003G027082P07AtanRatio = q11EdgeS003G027082P07AtanDown := by
  have hBridge1 : q11EdgeS003G027082P07AtanRatio = N3.frac (4938844091915237) (83870079163589052) := rfl
  have hInt2 : 0 < (83870079163589052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64746767392 : Int) * 83870079163589052 ≤ (4938844091915237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80076529565030528 rfl
  have hInt4 : (4938844091915237 : Int) * 1099511627776 < ((64746767392 : Int)+1) * 83870079163589052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3793549598558523 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P07AtanRatio) = N3.frac (64746767392) 1099511627776 := root129_rdn_cert (64746767392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64746767392 : Int) * 34359738368 = (2023336481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P07AtanRatio) = q11EdgeS003G027082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P07AtanUp_exact : rup q11EdgeS003G027082P07AtanRatio = q11EdgeS003G027082P07AtanUp := by
  have hBridge1 : q11EdgeS003G027082P07AtanRatio = N3.frac (4938844091915237) (83870079163589052) := rfl
  have hInt2 : 0 < (83870079163589052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64746767393 : Int)-1) * 83870079163589052 < (4938844091915237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80076529565030527 rfl
  have hInt4 : (4938844091915237 : Int) * 1099511627776 ≤ (64746767393 : Int) * 83870079163589052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3793549598558524 rfl
  have hBridge5 : (rup q11EdgeS003G027082P07AtanRatio) = N3.frac (64746767393) 1099511627776 := root129_rup_cert (64746767393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P07AtanUp = N3.frac (64746767393) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64746767393 : Int) * 1099511627776 = (64746767393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P07AtanRatio) = q11EdgeS003G027082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P07AtanH0 : Rat := ((7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS003G027082P07AtanH1 : Rat := ((2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS003G027082P07AtanH2 : Rat := ((1137517759432127458972877354390978152247685772838034107574928648837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS003G027082P07AtanH3 : Rat := ((137614759403531530641460612291991416873181119 : Rat) / (693 * 2 ^ 140))
def q11EdgeS003G027082P07AtanH4 : Rat := ((12949662813253415167415 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G027082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P07AtanP1 : Rat := ((4093890515345463361 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G027082P07AtanP2 : Rat := ((16759939551635543578875186763793416321 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G027082P07AtanP3 : Rat := ((68613357568204049642091129392967603114910882026924914881 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G027082P07AtanP4 : Rat := ((280895573774477425529352577110675426722798592936503066169004227304429175041 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G027082P07AtanP5 : Rat := ((1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G027082P07AtanP6 : Rat := ((4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G027082P07AtanH6_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 6 0 = q11EdgeS003G027082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P07AtanH5_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 5 1 = q11EdgeS003G027082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4093890515345463361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH6)) = q11EdgeS003G027082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P07AtanDown ^ 2) 5 0 q11EdgeS003G027082P07AtanH6 q11EdgeS003G027082P07AtanH5 q11EdgeS003G027082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fab5d2e7335d08b0 : q11EdgeS003G027082P07AtanH4 = N3.frac (12949662813253415167415) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanH4_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 4 2 = q11EdgeS003G027082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH4 = N3.frac (12949662813253415167415) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fab5d2e7335d08b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4093890515345463361 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-4093890515345463361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH5) = N3.frac (-4093890515345463361) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-4093890515345463361 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12949662813253415167415 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH5)) = N3.frac (12949662813253415167415) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12949662813253415167415 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12949662813253415167415 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH5)) = q11EdgeS003G027082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P07AtanDown ^ 2) 4 1 q11EdgeS003G027082P07AtanH5 q11EdgeS003G027082P07AtanH4 q11EdgeS003G027082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8ec66bb06eeb4e4 : q11EdgeS003G027082P07AtanH3 = N3.frac (137614759403531530641460612291991416873181119) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanH3_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 3 3 = q11EdgeS003G027082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH3 = N3.frac (137614759403531530641460612291991416873181119) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f8ec66bb06eeb4e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P07AtanH4 = N3.frac (12949662813253415167415) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fab5d2e7335d08b0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4093890515345463361 : Int) * (12949662813253415167415 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-53014501768100006684520645717188563581815 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH4) = N3.frac (-53014501768100006684520645717188563581815) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-53014501768100006684520645717188563581815 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137614759403531530641460612291991416873181119 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH4)) = N3.frac (137614759403531530641460612291991416873181119) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137614759403531530641460612291991416873181119 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137614759403531530641460612291991416873181119 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH4)) = q11EdgeS003G027082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P07AtanDown ^ 2) 3 2 q11EdgeS003G027082P07AtanH4 q11EdgeS003G027082P07AtanH3 q11EdgeS003G027082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8f9f816aef6ba68 : q11EdgeS003G027082P07AtanH2 = N3.frac (1137517759432127458972877354390978152247685772838034107574928648837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanH2_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 2 4 = q11EdgeS003G027082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH2 = N3.frac (1137517759432127458972877354390978152247685772838034107574928648837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d8f9f816aef6ba68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P07AtanH3 = N3.frac (137614759403531530641460612291991416873181119) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f8ec66bb06eeb4e4
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4093890515345463361 : Int) * (137614759403531530641460612291991416873181119 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-563379758293665648103257824253149541070036409207347545131480959 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH3) = N3.frac (-563379758293665648103257824253149541070036409207347545131480959) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-563379758293665648103257824253149541070036409207347545131480959 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1137517759432127458972877354390978152247685772838034107574928648837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH3)) = N3.frac (1137517759432127458972877354390978152247685772838034107574928648837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1137517759432127458972877354390978152247685772838034107574928648837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1137517759432127458972877354390978152247685772838034107574928648837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH3)) = q11EdgeS003G027082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P07AtanDown ^ 2) 2 3 q11EdgeS003G027082P07AtanH3 q11EdgeS003G027082P07AtanH2 q11EdgeS003G027082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4e74c22bae5462f : q11EdgeS003G027082P07AtanH1 = N3.frac (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanH1_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 1 5 = q11EdgeS003G027082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH1 = N3.frac (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a4e74c22bae5462f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P07AtanH2 = N3.frac (1137517759432127458972877354390978152247685772838034107574928648837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d8f9f816aef6ba68
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4093890515345463361 : Int) * (1137517759432127458972877354390978152247685772838034107574928648837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-4656873166376209098930726446756678877747722136675127695803999818711030491417418761157 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH2) = N3.frac (-4656873166376209098930726446756678877747722136675127695803999818711030491417418761157) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-4656873166376209098930726446756678877747722136675127695803999818711030491417418761157 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH2)) = N3.frac (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH2)) = q11EdgeS003G027082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P07AtanDown ^ 2) 1 4 q11EdgeS003G027082P07AtanH2 q11EdgeS003G027082P07AtanH1 q11EdgeS003G027082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c2a2611663f8f86 : q11EdgeS003G027082P07AtanH0 = N3.frac (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanH0_exact : hsum (-q11EdgeS003G027082P07AtanDown ^ 2) 0 6 = q11EdgeS003G027082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge8 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (-4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P07AtanH0 = N3.frac (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_5c2a2611663f8f86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P07AtanH1 = N3.frac (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a4e74c22bae5462f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4093890515345463361 : Int) * (2239125697354340867813047775934407658294232176968546019350039333429723418920598396632123 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-9166735455065232561926204487274068978761993573677796976728033191132702747401241223697177208245089292145403 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH1) = N3.frac (-9166735455065232561926204487274068978761993573677796976728033191132702747401241223697177208245089292145403) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-9166735455065232561926204487274068978761993573677796976728033191132702747401241223697177208245089292145403 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH1)) = N3.frac (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P07AtanDown ^ 2)) * q11EdgeS003G027082P07AtanH1)) = q11EdgeS003G027082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P07AtanDown ^ 2) 0 5 q11EdgeS003G027082P07AtanH1 q11EdgeS003G027082P07AtanH0 q11EdgeS003G027082P07AtanH1_exact hBridge33
theorem q11EdgeS003G027082P07AtanP0_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ada66a900e9a361 : q11EdgeS003G027082P07AtanP1 = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanP1_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP1 = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_1ada66a900e9a361
  have hBridge2 : q11EdgeS003G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge10 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4093890515345463361 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07AtanP0 * (q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4093890515345463361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (4093890515345463361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P07AtanP0 * (q11EdgeS003G027082P07AtanDown ^ 2)) = q11EdgeS003G027082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07AtanDown ^ 2) 0 q11EdgeS003G027082P07AtanP0 q11EdgeS003G027082P07AtanP1 q11EdgeS003G027082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_090b268b7ff0a321 : q11EdgeS003G027082P07AtanP2 = N3.frac (16759939551635543578875186763793416321) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanP2_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP2 = N3.frac (16759939551635543578875186763793416321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_090b268b7ff0a321
  have hBridge2 : q11EdgeS003G027082P07AtanP1 = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_1ada66a900e9a361
  have hBridge3 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge10 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4093890515345463361 : Int) * (4093890515345463361 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (16759939551635543578875186763793416321 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07AtanP1 * (q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (16759939551635543578875186763793416321) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16759939551635543578875186763793416321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (16759939551635543578875186763793416321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P07AtanP1 * (q11EdgeS003G027082P07AtanDown ^ 2)) = q11EdgeS003G027082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07AtanDown ^ 2) 1 q11EdgeS003G027082P07AtanP1 q11EdgeS003G027082P07AtanP2 q11EdgeS003G027082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_170470e506a99840 : q11EdgeS003G027082P07AtanP3 = N3.frac (68613357568204049642091129392967603114910882026924914881) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanP3_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP3 = N3.frac (68613357568204049642091129392967603114910882026924914881) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_170470e506a99840
  have hBridge2 : q11EdgeS003G027082P07AtanP2 = N3.frac (16759939551635543578875186763793416321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_090b268b7ff0a321
  have hBridge3 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge10 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16759939551635543578875186763793416321 : Int) * (4093890515345463361 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (68613357568204049642091129392967603114910882026924914881 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07AtanP2 * (q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (68613357568204049642091129392967603114910882026924914881) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68613357568204049642091129392967603114910882026924914881 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (68613357568204049642091129392967603114910882026924914881 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P07AtanP2 * (q11EdgeS003G027082P07AtanDown ^ 2)) = q11EdgeS003G027082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07AtanDown ^ 2) 2 q11EdgeS003G027082P07AtanP2 q11EdgeS003G027082P07AtanP3 q11EdgeS003G027082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1cecf2d8a5e8dc92 : q11EdgeS003G027082P07AtanP4 = N3.frac (280895573774477425529352577110675426722798592936503066169004227304429175041) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanP4_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP4 = N3.frac (280895573774477425529352577110675426722798592936503066169004227304429175041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1cecf2d8a5e8dc92
  have hBridge2 : q11EdgeS003G027082P07AtanP3 = N3.frac (68613357568204049642091129392967603114910882026924914881) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_170470e506a99840
  have hBridge3 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge10 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68613357568204049642091129392967603114910882026924914881 : Int) * (4093890515345463361 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (280895573774477425529352577110675426722798592936503066169004227304429175041 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07AtanP3 * (q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (280895573774477425529352577110675426722798592936503066169004227304429175041) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280895573774477425529352577110675426722798592936503066169004227304429175041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (280895573774477425529352577110675426722798592936503066169004227304429175041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P07AtanP3 * (q11EdgeS003G027082P07AtanDown ^ 2)) = q11EdgeS003G027082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07AtanDown ^ 2) 3 q11EdgeS003G027082P07AtanP3 q11EdgeS003G027082P07AtanP4 q11EdgeS003G027082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96939032c5222edf : q11EdgeS003G027082P07AtanP5 = N3.frac (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanP5_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP5 = N3.frac (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_96939032c5222edf
  have hBridge2 : q11EdgeS003G027082P07AtanP4 = N3.frac (280895573774477425529352577110675426722798592936503066169004227304429175041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1cecf2d8a5e8dc92
  have hBridge3 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge10 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280895573774477425529352577110675426722798592936503066169004227304429175041 : Int) * (4093890515345463361 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07AtanP4 * (q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P07AtanP4 * (q11EdgeS003G027082P07AtanDown ^ 2)) = q11EdgeS003G027082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07AtanDown ^ 2) 4 q11EdgeS003G027082P07AtanP4 q11EdgeS003G027082P07AtanP5 q11EdgeS003G027082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_150e09d4f4720f16 : q11EdgeS003G027082P07AtanP6 = N3.frac (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanP6_exact : (q11EdgeS003G027082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P07AtanP6 = N3.frac (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_150e09d4f4720f16
  have hBridge2 : q11EdgeS003G027082P07AtanP5 = N3.frac (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_96939032c5222edf
  have hBridge3 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2023336481 : Int) * (2023336481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4093890515345463361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P07AtanDown ^ 2) = (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanDown) := pow_two q11EdgeS003G027082P07AtanDown
  have hBridge10 : (q11EdgeS003G027082P07AtanDown ^ 2) = N3.frac (4093890515345463361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1149955725277855010462389796966197580146708295773863117099619001982056211577420709111121172801 : Int) * (4093890515345463361 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P07AtanP5 * (q11EdgeS003G027082P07AtanDown ^ 2)) = N3.frac (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P07AtanP5 * (q11EdgeS003G027082P07AtanDown ^ 2)) = q11EdgeS003G027082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P07AtanDown ^ 2) 5 q11EdgeS003G027082P07AtanP5 q11EdgeS003G027082P07AtanP6 q11EdgeS003G027082P07AtanP5_exact hBridge19
def q11EdgeS003G027082P07AtanSeries : QI := ⟨((246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839 : Rat) / (45045 * 2 ^ 455)), ((246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS003G027082P07AtanShifted : QI := ⟨((121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207 : Rat) / (4295825958251953125 * 2 ^ 455)), ((121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS003G027082P07AtanPositive : QI := ⟨((506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111 : Rat) / (4295825958251953125 * 2 ^ 455)), ((506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS003G027082P07AtanValue : QI := ⟨((696539927361 : Rat) / 549755813888), ((348269963681 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9b2d2518f51ac734 : q11EdgeS003G027082P07AtanSeries.lo = N3.frac (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c888e1bffab74f54 : q11EdgeS003G027082P07AtanSeries.hi = N3.frac (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanSeries_exact : atser q11EdgeS003G027082P07AtanRatio = q11EdgeS003G027082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P07AtanRatio q11EdgeS003G027082P07AtanDown q11EdgeS003G027082P07AtanUp q11EdgeS003G027082P07AtanH0 q11EdgeS003G027082P07AtanP6 q11EdgeS003G027082P07AtanSeries
    q11EdgeS003G027082P07AtanDown_exact q11EdgeS003G027082P07AtanUp_exact q11EdgeS003G027082P07AtanH0_exact q11EdgeS003G027082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P07AtanDown = N3.frac (2023336481) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G027082P07AtanUp = N3.frac (64746767393) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P07AtanH0 = N3.frac (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_5c2a2611663f8f86
  have hBridge7 : q11EdgeS003G027082P07AtanP6 = N3.frac (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_150e09d4f4720f16
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2023336481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2023336481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2023336481 : Int) * (7937805968950532555169568197734457180881335693894416296774017295284555062899198618738917109318340414619626757 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (16060852396077165803252732475493548764809622241464021455463791806474189534617198190959261201718863203276556556041822117 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanH0) = N3.frac (16060852396077165803252732475493548764809622241464021455463791806474189534617198190959261201718863203276556556041822117) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2023336481 : Int) * (4707792836782223936732883804817719392330611619967981520947085390715277077017822629737055920226221125349095244161 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) = N3.frac (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) / (13 : Rat)) = N3.frac (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((16060852396077165803252732475493548764809622241464021455463791806474189534617198190959261201718863203276556556041822117 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanH0) - ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) / (13 : Rat))) = N3.frac (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((16060852396077165803252732475493548764809622241464021455463791806474189534617198190959261201718863203276556556041822117 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (9525448991651952343503079754621775201723678103723725063266103541656358793953207213934340680930738975691698267854553537441 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (246497000885042211344812946512857813377248244083595489477269388239377258860398963422885520617507689311700658306070435046287081529795980604969 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanH0) + ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) / (13 : Rat))) = N3.frac (246497000885042211344812946512857813377248244083595489477269388239377258860398963422885520617507689311700658306070435046287081529795980604969) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64746767393 : Int) * 34359738368 - (2023336481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS003G027082P07AtanUp - q11EdgeS003G027082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((246497000885042211344812946512857813377248244083595489477269388239377258860398963422885520617507689311700658306070435046287081529795980604969 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanH0) + ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P07AtanUp - q11EdgeS003G027082P07AtanDown)) = N3.frac (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082P07AtanSeries.lo = N3.frac (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b2d2518f51ac734
  have hBridge52 : q11EdgeS003G027082P07AtanSeries.hi = N3.frac (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c888e1bffab74f54
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanH0) - ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) / (13 : Rat))) = q11EdgeS003G027082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanH0) + ((q11EdgeS003G027082P07AtanDown * q11EdgeS003G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P07AtanUp - q11EdgeS003G027082P07AtanDown)) = q11EdgeS003G027082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4877666ed3f05fed : q11EdgeS003G027082P07AtanShifted.lo = N3.frac (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5850184cb1b44dce : q11EdgeS003G027082P07AtanShifted.hi = N3.frac (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanShifted_exact : atanS q11EdgeS003G027082P07AtanReduced = q11EdgeS003G027082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P07AtanReduced q11EdgeS003G027082P07AtanRatio q11EdgeS003G027082P07AtanIndex q11EdgeS003G027082P07AtanSeries q11EdgeS003G027082P07AtanShifted
    q11EdgeS003G027082P07AtanIndex_exact q11EdgeS003G027082P07AtanRatio_exact q11EdgeS003G027082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P07AtanSeries.lo = N3.frac (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b2d2518f51ac734
  have hBridge9 : q11EdgeS003G027082P07AtanSeries.hi = N3.frac (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c888e1bffab74f54
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (246497000885042145333451434364828072900905544554693341532180129433962570426301419744319078521781696746719739456049333502818085297739966138839 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P07AtanSeries.lo) = N3.frac (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (246497000888853701407425010274750808583691274034196512062117522322279915498240321357764195122812732253685551106833282552932480208172327679529 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P07AtanSeries.hi) = N3.frac (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P07AtanShifted.lo = N3.frac (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4877666ed3f05fed
  have hBridge21 : q11EdgeS003G027082P07AtanShifted.hi = N3.frac (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5850184cb1b44dce
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P07AtanSeries.lo) = q11EdgeS003G027082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P07AtanSeries.hi) = q11EdgeS003G027082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_db6f4759be95b636 : q11EdgeS003G027082P07AtanPositive.lo = N3.frac (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87abe0e0e2eb4690 : q11EdgeS003G027082P07AtanPositive.hi = N3.frac (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P07AtanPositive_exact : atanP q11EdgeS003G027082P07AtanMagnitude = q11EdgeS003G027082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P07AtanMagnitude q11EdgeS003G027082P07AtanReduced q11EdgeS003G027082P07AtanShifted q11EdgeS003G027082P07AtanPositive
    q11EdgeS003G027082P07AtanReduced_exact q11EdgeS003G027082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P07AtanMagnitude = N3.frac (19443616033084763) (6095615031250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6095615031250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095615031249999 rfl
  have hInt7 : (1 : Int) * 6095615031250000 < (19443616033084763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13348001001834762 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P07AtanShifted.lo = N3.frac (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4877666ed3f05fed
  have hBridge24 : q11EdgeS003G027082P07AtanShifted.hi = N3.frac (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5850184cb1b44dce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (121416864903605555553929515013280003466695408390763038381462554862818856782124236723702633029908839485809408751004112309568111271705468760715840814346871769 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P07AtanShifted.hi) = N3.frac (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (121416864903242057239801103606199161214603708031739004589164514919895275941971867083819530406475111656089841425802054673149803095322883988905870632941575207 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P07AtanShifted.lo) = N3.frac (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P07AtanPositive.lo = N3.frac (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_db6f4759be95b636
  have hBridge46 : q11EdgeS003G027082P07AtanPositive.hi = N3.frac (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_87abe0e0e2eb4690
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P07AtanShifted.hi) = q11EdgeS003G027082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P07AtanShifted.lo) = q11EdgeS003G027082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P07AtanValue_exact : atanI q11EdgeS003G027082P07AtanArgument = q11EdgeS003G027082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P07AtanArgument q11EdgeS003G027082P07AtanMagnitude q11EdgeS003G027082P07AtanPositive q11EdgeS003G027082P07AtanValue
    q11EdgeS003G027082P07AtanMagnitude_exact q11EdgeS003G027082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P07AtanArgument = N3.frac (19443616033084763) (6095615031250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6095615031250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095615031249999 rfl
  have hInt7 : (0 : Int) * 6095615031250000 ≤ (19443616033084763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19443616033084763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P07AtanPositive.lo = N3.frac (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_db6f4759be95b636
  have hBridge10 : q11EdgeS003G027082P07AtanPositive.hi = N3.frac (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_87abe0e0e2eb4690
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1393079854722 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58839180087200335281106766330258481995984040065417944108873958349778853249938436578645210551868813568942561122960056945235796113600386287144883527285211136 rfl
  have hInt13 : (506373407621242676106545468527912580008113545055609074179409154778068085290863275086242142740352277814660009024953824582637642466133328941043238972531203111 : Int) * 1099511627776 < ((1393079854722 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 340824520302150401837964167828862175352157745727553760302499650318335120542395663228828860241606281776327797589860499512479854891782269712855116472714788863 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P07AtanPositive.lo) = N3.frac (1393079854722) 1099511627776 := root129_rdn_cert (1393079854722 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1393079854724 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58846104956185431940872238921436764968519638735906981206041999900615064042943525981550537621844256500243252346979766205629817654392781947503588781512982527 rfl
  have hInt17 : (506373407621606174422672198436940175945800600085428711258447903649956524653072512769465815232747676143416946704123257695782302436080016495141787408963412953 : Int) * 1099511627776 ≤ (1393079854724 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 340817595433165305178198695237683892379622147057064723205331608767498909749390573825923533171630838845027106365840790252085833350989874052496411218487017472 rfl
  have hBridge18 : (rup q11EdgeS003G027082P07AtanPositive.hi) = N3.frac (1393079854724) 1099511627776 := root129_rup_cert (1393079854724 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P07AtanValue.lo = N3.frac (696539927361) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G027082P07AtanValue.hi = N3.frac (348269963681) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393079854722 : Int) * 549755813888 = (696539927361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P07AtanPositive.lo) = q11EdgeS003G027082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1393079854724 : Int) * 274877906944 = (348269963681 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P07AtanPositive.hi) = q11EdgeS003G027082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P07 : EV := ⟨⟨((-486487900575 : Rat) / 1099511627776), ((-486487900571 : Rat) / 1099511627776)⟩, ⟨((520975580787 : Rat) / 2199023255552), ((520975580791 : Rat) / 2199023255552)⟩, ⟨((696539927361 : Rat) / 549755813888), ((348269963681 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G027082P07AtU_exact : edge q11EdgeS003G027082P07U q11EdgeS003G027082Y = q11EdgeS003G027082P07 := by
  refine q11Edge082_exact q11EdgeS003G027082P07U q11EdgeS003G027082Y q11EdgeS003G027082P07LogArgument q11EdgeS003G027082P07AtanArgument q11EdgeS003G027082P07LogValue q11EdgeS003G027082P07AtanValue q11EdgeS003G027082P07
    q11EdgeS003G027082P07LogArgument_exact q11EdgeS003G027082P07AtanArgument_exact q11EdgeS003G027082P07LogValue_exact q11EdgeS003G027082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P07U = N3.frac (19443616033084763) (16078465312825625) := rfl
  have hBridge5 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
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
  have hInt17 : 0 < (16078465312825625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16078465312825624 rfl
  have hInt18 : (0 : Int) * 16078465312825625 ≤ (19443616033084763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19443616033084763 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P07LogValue.lo = N3.frac (520975580787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082P07LogValue.hi = N3.frac (520975580791) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (520975580787 : Int) * (2199023255552 : Int) = (520975580787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) = N3.frac (520975580787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (520975580791 : Int) * (2199023255552 : Int) = (520975580791 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) = N3.frac (520975580791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P07AtanValue.lo = N3.frac (696539927361) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G027082P07AtanValue.hi = N3.frac (348269963681) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((520975580787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1678047674765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1678047674765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7071383827297942397517824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19443616033084763 : Int) * (-1678047674765 : Int) * (7071383827297942397517824000 : Int) = (-6525462934668271972460221139 : Int) * 16078465312825625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) - (1 : Rat))) = N3.frac (-6525462934668271972460221139) (7071383827297942397517824000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (696539927361 : Int) * (883922978412242799689728 : Int) = (424583925108749474503125 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.lo) = N3.frac (424583925108749474503125) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7071383827297942397517824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7071383827297942397517824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6525462934668271972460221139 : Int) * 883922978412242799689728 + (424583925108749474503125 : Int) * 7071383827297942397517824000) * (7071383827297942397517824000 : Int) = (-3128791533798276176435221139 : Int) * 7071383827297942397517824000 * 883922978412242799689728 := rfl
  have hBridge57 : ((q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.lo)) = N3.frac (-3128791533798276176435221139) (7071383827297942397517824000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((520975580791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1678047674761 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1678047674761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16078465312825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19443616033084763 : Int) * (-1678047674761 : Int) * (35356919136489711987589120000 : Int) = (-32627314673263585398168766643 : Int) * 16078465312825625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) - (1 : Rat))) = N3.frac (-32627314673263585398168766643) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (348269963681 : Int) * (441961489206121399844864 : Int) = (212291962554679518003125 : Int) * 25725544500521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.hi) = N3.frac (212291962554679518003125) (441961489206121399844864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32627314673263585398168766643 : Int) * 441961489206121399844864 + (212291962554679518003125 : Int) * 35356919136489711987589120000) * (35356919136489711987589120000 : Int) = (-15643957668889223957918766643 : Int) * 35356919136489711987589120000 * 441961489206121399844864 := rfl
  have hBridge77 : ((q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.hi)) = N3.frac (-15643957668889223957918766643) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7071383827297942397517824000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-486487900575 : Int) * 7071383827297942397517824000 ≤ (-3128791533798276176435221139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3874013210636921341934043136 rfl
  have hInt80 : (-3128791533798276176435221139 : Int) * 1099511627776 < ((-486487900575 : Int)+1) * 7071383827297942397517824000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3197370616661021055583780863 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.lo))) = N3.frac (-486487900575) 1099511627776 := root129_rdn_cert (-486487900575 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35356919136489711987589120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-486487900571 : Int)-1) * 35356919136489711987589120000 < (-15643957668889223957918766643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25622034722491871725755564031 rfl
  have hInt84 : (-15643957668889223957918766643 : Int) * 1099511627776 ≤ (-486487900571 : Int) * 35356919136489711987589120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9734884413997840261833555968 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.hi))) = N3.frac (-486487900571) 1099511627776 := root129_rup_cert (-486487900571 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P07.g.lo = N3.frac (-486487900575) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-486487900575 : Int) * 1099511627776 = (-486487900575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.lo))) = q11EdgeS003G027082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P07.g.hi = N3.frac (-486487900571) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-486487900571 : Int) * 1099511627776 = (-486487900571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P07AtanValue.hi))) = q11EdgeS003G027082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P07.l.lo = N3.frac (520975580787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (520975580787 : Int) * 2199023255552 = (520975580787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.lo) = q11EdgeS003G027082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P07.l.hi = N3.frac (520975580791) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (520975580791 : Int) * 2199023255552 = (520975580791 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P07LogValue.hi) = q11EdgeS003G027082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P07.a.lo = N3.frac (696539927361) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (696539927361 : Int) * 549755813888 = (696539927361 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G027082P07AtanValue.lo = q11EdgeS003G027082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P07.a.hi = N3.frac (348269963681) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (348269963681 : Int) * 274877906944 = (348269963681 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G027082P07AtanValue.hi = q11EdgeS003G027082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P07_exact : edge (q11EdgeS003G027082X - pinnedEdge 7) q11EdgeS003G027082Y = q11EdgeS003G027082P07 := by
  rw [q11EdgeS003G027082P07U_exact]
  exact q11EdgeS003G027082P07AtU_exact

end Li2Lean.P0.Q11Data
end
