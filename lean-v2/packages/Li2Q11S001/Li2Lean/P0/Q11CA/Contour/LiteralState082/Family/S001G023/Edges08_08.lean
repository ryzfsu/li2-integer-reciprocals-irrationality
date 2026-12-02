/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082P08U : Rat := ((360335428044027132119 : Rat) / 313242445333504405000)
def q11EdgeS001G023082P08LogArgument : Rat := ((131058326195369270699769462226623881430161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082P08AtanArgument : Rat := ((360335428044027132119 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082P08U_exact : q11EdgeS001G023082X - pinnedEdge 8 = q11EdgeS001G023082P08U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (40 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (360335428044027132119 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 8) = N3.frac (360335428044027132119) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P08U = N3.frac (360335428044027132119) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360335428044027132119 : Int) * 313242445333504405000 = (360335428044027132119 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 8) = q11EdgeS001G023082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P08LogArgument_exact : q11EdgeS001G023082P08U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P08LogArgument := by
  have hBridge1 : q11EdgeS001G023082P08U = N3.frac (360335428044027132119) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360335428044027132119 : Int) * (360335428044027132119 : Int) * (98120829558513495592165638154404025000000 : Int) = (129841620703672254993363212226623881430161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082P08U * q11EdgeS001G023082P08U) = N3.frac (129841620703672254993363212226623881430161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08U ^ 2) = (q11EdgeS001G023082P08U * q11EdgeS001G023082P08U) := pow_two q11EdgeS001G023082P08U
  have hBridge8 : (q11EdgeS001G023082P08U ^ 2) = N3.frac (129841620703672254993363212226623881430161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((129841620703672254993363212226623881430161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (131058326195369270699769462226623881430161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P08U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P08LogArgument = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131058326195369270699769462226623881430161 : Int) * 98120829558513495592165638154404025000000 = (131058326195369270699769462226623881430161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P08U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P08AtanArgument_exact : q11EdgeS001G023082P08U / q11EdgeS001G023082Y = q11EdgeS001G023082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P08U = N3.frac (360335428044027132119) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360335428044027132119 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (360335428044027132119 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P08U / q11EdgeS001G023082Y) = N3.frac (360335428044027132119) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P08AtanArgument = N3.frac (360335428044027132119) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360335428044027132119 : Int) * 34881305762500000000 = (360335428044027132119 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P08U / q11EdgeS001G023082Y) = q11EdgeS001G023082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P08LogK : Int := 1
def q11EdgeS001G023082P08LogDown : Rat := ((734299507133 : Rat) / 1099511627776)
def q11EdgeS001G023082P08LogUp : Rat := ((367149753567 : Rat) / 549755813888)
def q11EdgeS001G023082P08LogY : Rat := ((-365212120643 : Rat) / 1833811134909)
theorem q11EdgeS001G023082P08LogK_exact : logRed q11EdgeS001G023082P08LogArgument = q11EdgeS001G023082P08LogK := by
  have hBridge1 : q11EdgeS001G023082P08LogArgument = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (24087627962744052735004200653554746859441 : Int) * 131058326195369270699769462226623881430161 + (-32173435722243135302435995037337527872093 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P08LogArgument.num = (131058326195369270699769462226623881430161 : Int) ∧ q11EdgeS001G023082P08LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (24087627962744052735004200653554746859441) (-32173435722243135302435995037337527872093) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 131058326195369270699769462226623881430161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131058326195369270699769462226623881430161 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131058326195369270699769462226623881430161 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131058326195369270699769462226623881430161 : Int) * 1 * (98120829558513495592165638154404025000000 : Int) = (131058326195369270699769462226623881430161 : Int) * 98120829558513495592165638154404025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P08LogArgument / pow2z (0 : Int)) = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt41 : (4 : Int) * 98120829558513495592165638154404025000000 < (131058326195369270699769462226623881430161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691660352053829730645834062255544290482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131058326195369270699769462226623881430161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G023082P08LogDown_exact : rdn (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK) = q11EdgeS001G023082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogArgument = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196241659117026991184331276308808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131058326195369270699769462226623881430161 : Int) * 1 * (196241659117026991184331276308808050000000 : Int) = (131058326195369270699769462226623881430161 : Int) * 98120829558513495592165638154404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK) = N3.frac (131058326195369270699769462226623881430161) (196241659117026991184331276308808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196241659117026991184331276308808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734299507133 : Int) * 196241659117026991184331276308808050000000 ≤ (131058326195369270699769462226623881430161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73332225601111854976778654488719321751936 rfl
  have hInt18 : (131058326195369270699769462226623881430161 : Int) * 1099511627776 < ((734299507133 : Int)+1) * 196241659117026991184331276308808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122909433515915136207552621820088728248063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK)) = N3.frac (734299507133) 1099511627776 := root129_rdn_cert (734299507133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P08LogDown = N3.frac (734299507133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734299507133 : Int) * 1099511627776 = (734299507133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK)) = q11EdgeS001G023082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P08LogUp_exact : rup (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK) = q11EdgeS001G023082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogArgument = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196241659117026991184331276308808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131058326195369270699769462226623881430161 : Int) * 1 * (196241659117026991184331276308808050000000 : Int) = (131058326195369270699769462226623881430161 : Int) * 98120829558513495592165638154404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK) = N3.frac (131058326195369270699769462226623881430161) (196241659117026991184331276308808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196241659117026991184331276308808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734299507134 : Int)-1) * 196241659117026991184331276308808050000000 < (131058326195369270699769462226623881430161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73332225601111854976778654488719321751935 rfl
  have hInt18 : (131058326195369270699769462226623881430161 : Int) * 1099511627776 ≤ (734299507134 : Int) * 196241659117026991184331276308808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122909433515915136207552621820088728248064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK)) = N3.frac (734299507134) 1099511627776 := root129_rup_cert (734299507134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P08LogUp = N3.frac (367149753567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734299507134 : Int) * 549755813888 = (367149753567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P08LogArgument / pow2z q11EdgeS001G023082P08LogK)) = q11EdgeS001G023082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P08LogY_exact : logCoordinate q11EdgeS001G023082P08LogDown = q11EdgeS001G023082P08LogY := by
  have hBridge1 : q11EdgeS001G023082P08LogDown = N3.frac (734299507133) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734299507133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365212120643 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P08LogDown - (1 : Rat)) = N3.frac (-365212120643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734299507133 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833811134909 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P08LogDown + (1 : Rat)) = N3.frac (1833811134909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365212120643 : Int) * 1099511627776 * (1833811134909 : Int) = (-365212120643 : Int) * 1099511627776 * (1833811134909 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P08LogDown - (1 : Rat)) / (q11EdgeS001G023082P08LogDown + (1 : Rat))) = N3.frac (-365212120643) (1833811134909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P08LogDown = ((q11EdgeS001G023082P08LogDown - (1 : Rat)) / (q11EdgeS001G023082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P08LogDown = N3.frac (-365212120643) (1833811134909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt23 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365212120643 : Int) * 1833811134909 = (-365212120643 : Int) * 1833811134909 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P08LogDown = q11EdgeS001G023082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P08LogH0 : Rat := ((55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124 : Rat) / 55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795)
def q11EdgeS001G023082P08LogH1 : Rat := ((5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121 : Rat) / 16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195)
def q11EdgeS001G023082P08LogH2 : Rat := ((1004640536442125410569083692195829422718512002705668723675183548054125139744 : Rat) / 4880531357033713112663388293549075510040224761021164704503271084095544228595)
def q11EdgeS001G023082P08LogH3 : Rat := ((42786456608676274304195756327251465168938822826445 : Rat) / 290260468703152589490793580772417543721026933363999)
def q11EdgeS001G023082P08LogH4 : Rat := ((1414515374120725750497116 : Rat) / 12330498687892860194273697)
def q11EdgeS001G023082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P08LogP1 : Rat := ((133379893064557186733449 : Rat) / 3362863278516234598438281)
def q11EdgeS001G023082P08LogP2 : Rat := ((17790195873912710321944524640851403566975435601 : Rat) / 11308849429992958032108840809314969235884166234961)
def q11EdgeS001G023082P08LogP3 : Rat := ((2372854423260003791137773010075919668503918845831888441319345052117849 : Rat) / 38030114470392569709065363326356432545767985150814270424700813642302942041)
def q11EdgeS001G023082P08LogP4 : Rat := ((316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201 : Rat) / 127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521)
def q11EdgeS001G023082P08LogP5 : Rat := ((42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249 : Rat) / 430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401)
def q11EdgeS001G023082P08LogP6 : Rat := ((5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801 : Rat) / 1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681)
theorem q11EdgeS001G023082P08LogH6_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 6 0 = q11EdgeS001G023082P08LogH6 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P08LogH5_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 5 1 = q11EdgeS001G023082P08LogH5 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133379893064557186733449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3362863278516234598438281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH6)) = q11EdgeS001G023082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 5 0 q11EdgeS001G023082P08LogH6 q11EdgeS001G023082P08LogH5 q11EdgeS001G023082P08LogH6_exact hBridge32
theorem q11EdgeS001G023082P08LogH4_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 4 2 = q11EdgeS001G023082P08LogH4 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH4 = N3.frac (1414515374120725750497116) (12330498687892860194273697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36991496063678580582821091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133379893064557186733449 : Int) * (1 : Int) * (36991496063678580582821091 : Int) = (133379893064557186733449 : Int) * 3362863278516234598438281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH5) = N3.frac (133379893064557186733449) (36991496063678580582821091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36991496063678580582821091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12330498687892860194273697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36991496063678580582821091 + (133379893064557186733449 : Int) * 9) * (12330498687892860194273697 : Int) = (1414515374120725750497116 : Int) * 9 * 36991496063678580582821091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH5)) = N3.frac (1414515374120725750497116) (12330498687892860194273697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12330498687892860194273697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12330498687892860194273697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1414515374120725750497116 : Int) * 12330498687892860194273697 = (1414515374120725750497116 : Int) * 12330498687892860194273697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH5)) = q11EdgeS001G023082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 4 1 q11EdgeS001G023082P08LogH5 q11EdgeS001G023082P08LogH4 q11EdgeS001G023082P08LogH5_exact hBridge32
theorem q11EdgeS001G023082P08LogH3_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 3 3 = q11EdgeS001G023082P08LogH3 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH3 = N3.frac (42786456608676274304195756327251465168938822826445) (290260468703152589490793580772417543721026933363999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P08LogH4 = N3.frac (1414515374120725750497116) (12330498687892860194273697) := rfl
  have hInt19 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12330498687892860194273697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41465781243307512784399082967488220531575276194857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133379893064557186733449 : Int) * (1414515374120725750497116 : Int) * (41465781243307512784399082967488220531575276194857 : Int) = (188667909338394502828096194251892091051935233084 : Int) * 3362863278516234598438281 * 12330498687892860194273697 := rfl
  have hBridge23 : ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH4) = N3.frac (188667909338394502828096194251892091051935233084) (41465781243307512784399082967488220531575276194857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41465781243307512784399082967488220531575276194857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290260468703152589490793580772417543721026933363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41465781243307512784399082967488220531575276194857 + (188667909338394502828096194251892091051935233084 : Int) * 7) * (290260468703152589490793580772417543721026933363999 : Int) = (42786456608676274304195756327251465168938822826445 : Int) * 7 * 41465781243307512784399082967488220531575276194857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH4)) = N3.frac (42786456608676274304195756327251465168938822826445) (290260468703152589490793580772417543721026933363999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290260468703152589490793580772417543721026933363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290260468703152589490793580772417543721026933363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42786456608676274304195756327251465168938822826445 : Int) * 290260468703152589490793580772417543721026933363999 = (42786456608676274304195756327251465168938822826445 : Int) * 290260468703152589490793580772417543721026933363999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH4)) = q11EdgeS001G023082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 3 2 q11EdgeS001G023082P08LogH4 q11EdgeS001G023082P08LogH3 q11EdgeS001G023082P08LogH4_exact hBridge32
theorem q11EdgeS001G023082P08LogH2_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 2 4 = q11EdgeS001G023082P08LogH2 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH2 = N3.frac (1004640536442125410569083692195829422718512002705668723675183548054125139744) (4880531357033713112663388293549075510040224761021164704503271084095544228595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P08LogH3 = N3.frac (42786456608676274304195756327251465168938822826445) (290260468703152589490793580772417543721026933363999) := rfl
  have hInt19 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290260468703152589490793580772417543721026933363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (976106271406742622532677658709815102008044952204232940900654216819108845719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133379893064557186733449 : Int) * (42786456608676274304195756327251465168938822826445 : Int) * (976106271406742622532677658709815102008044952204232940900654216819108845719 : Int) = (5706853007076557607281206697202864142093410100287156554905866247003258805 : Int) * 3362863278516234598438281 * 290260468703152589490793580772417543721026933363999 := rfl
  have hBridge23 : ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH3) = N3.frac (5706853007076557607281206697202864142093410100287156554905866247003258805) (976106271406742622532677658709815102008044952204232940900654216819108845719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (976106271406742622532677658709815102008044952204232940900654216819108845719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4880531357033713112663388293549075510040224761021164704503271084095544228595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 976106271406742622532677658709815102008044952204232940900654216819108845719 + (5706853007076557607281206697202864142093410100287156554905866247003258805 : Int) * 5) * (4880531357033713112663388293549075510040224761021164704503271084095544228595 : Int) = (1004640536442125410569083692195829422718512002705668723675183548054125139744 : Int) * 5 * 976106271406742622532677658709815102008044952204232940900654216819108845719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH3)) = N3.frac (1004640536442125410569083692195829422718512002705668723675183548054125139744) (4880531357033713112663388293549075510040224761021164704503271084095544228595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4880531357033713112663388293549075510040224761021164704503271084095544228595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4880531357033713112663388293549075510040224761021164704503271084095544228595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1004640536442125410569083692195829422718512002705668723675183548054125139744 : Int) * 4880531357033713112663388293549075510040224761021164704503271084095544228595 = (1004640536442125410569083692195829422718512002705668723675183548054125139744 : Int) * 4880531357033713112663388293549075510040224761021164704503271084095544228595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH3)) = q11EdgeS001G023082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 2 3 q11EdgeS001G023082P08LogH3 q11EdgeS001G023082P08LogH2 q11EdgeS001G023082P08LogH3_exact hBridge32
theorem q11EdgeS001G023082P08LogH1_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 1 5 = q11EdgeS001G023082P08LogH1 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH1 = N3.frac (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121) (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P08LogH2 = N3.frac (1004640536442125410569083692195829422718512002705668723675183548054125139744) (4880531357033713112663388293549075510040224761021164704503271084095544228595) := rfl
  have hInt19 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4880531357033713112663388293549075510040224761021164704503271084095544228595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133379893064557186733449 : Int) * (1004640536442125410569083692195829422718512002705668723675183548054125139744 : Int) * (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) = (133998847318970054665372117151499805471583673464148304122614817315971016954374560242479430004097056 : Int) * 3362863278516234598438281 * 4880531357033713112663388293549075510040224761021164704503271084095544228595 := rfl
  have hBridge23 : ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH2) = N3.frac (133998847318970054665372117151499805471583673464148304122614817315971016954374560242479430004097056) (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 + (133998847318970054665372117151499805471583673464148304122614817315971016954374560242479430004097056 : Int) * 3) * (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) = (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121 : Int) * 3 * 16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH2)) = N3.frac (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121) (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121 : Int) * 16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 = (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121 : Int) * 16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH2)) = q11EdgeS001G023082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 1 4 q11EdgeS001G023082P08LogH2 q11EdgeS001G023082P08LogH1 q11EdgeS001G023082P08LogH2_exact hBridge32
theorem q11EdgeS001G023082P08LogH0_exact : hsum (q11EdgeS001G023082P08LogY ^ 2) 0 6 = q11EdgeS001G023082P08LogH0 := by
  have hBridge1 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt2 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge6 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge8 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P08LogH0 = N3.frac (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124) (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P08LogH1 = N3.frac (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121) (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195) := rfl
  have hInt19 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133379893064557186733449 : Int) * (5604852074057530047940879714580325173915859548659696078294320930246073535422524112528625813291712121 : Int) * (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) = (747574570280454915596930297527523956472082987575451968051529468718704219791268162882989936617996855248865458786844469435329 : Int) * 3362863278516234598438281 * 16412559680215679979826522792286476105332827625586643322515118338790307555404448656858439149862845195 := rfl
  have hBridge23 : ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH1) = N3.frac (747574570280454915596930297527523956472082987575451968051529468718704219791268162882989936617996855248865458786844469435329) (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 + (747574570280454915596930297527523956472082987575451968051529468718704219791268162882989936617996855248865458786844469435329 : Int) * 1) * (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) = (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124 : Int) * 1 * 55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH1)) = N3.frac (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124) (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124 : Int) * 55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 = (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124 : Int) * 55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P08LogY ^ 2) * q11EdgeS001G023082P08LogH1)) = q11EdgeS001G023082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 0 5 q11EdgeS001G023082P08LogH1 q11EdgeS001G023082P08LogH0 q11EdgeS001G023082P08LogH1_exact hBridge32
theorem q11EdgeS001G023082P08LogP0_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P08LogP0 := by
  have hBridge1 : q11EdgeS001G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P08LogP1_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P08LogP1 := by
  have hBridge1 : q11EdgeS001G023082P08LogP1 = N3.frac (133379893064557186733449) (3362863278516234598438281) := rfl
  have hBridge2 : q11EdgeS001G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt4 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge8 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge10 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133379893064557186733449 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1 * 3362863278516234598438281 := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogP0 * (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133379893064557186733449 : Int) * 3362863278516234598438281 = (133379893064557186733449 : Int) * 3362863278516234598438281 := rfl
  have hBridge19 : (q11EdgeS001G023082P08LogP0 * (q11EdgeS001G023082P08LogY ^ 2)) = q11EdgeS001G023082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 0 q11EdgeS001G023082P08LogP0 q11EdgeS001G023082P08LogP1 q11EdgeS001G023082P08LogP0_exact hBridge19
theorem q11EdgeS001G023082P08LogP2_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P08LogP2 := by
  have hBridge1 : q11EdgeS001G023082P08LogP2 = N3.frac (17790195873912710321944524640851403566975435601) (11308849429992958032108840809314969235884166234961) := rfl
  have hBridge2 : q11EdgeS001G023082P08LogP1 = N3.frac (133379893064557186733449) (3362863278516234598438281) := rfl
  have hBridge3 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt4 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge8 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge10 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge9.trans hBridge8
  have hInt11 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11308849429992958032108840809314969235884166234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133379893064557186733449 : Int) * (133379893064557186733449 : Int) * (11308849429992958032108840809314969235884166234961 : Int) = (17790195873912710321944524640851403566975435601 : Int) * 3362863278516234598438281 * 3362863278516234598438281 := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogP1 * (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (17790195873912710321944524640851403566975435601) (11308849429992958032108840809314969235884166234961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11308849429992958032108840809314969235884166234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11308849429992958032108840809314969235884166234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17790195873912710321944524640851403566975435601 : Int) * 11308849429992958032108840809314969235884166234961 = (17790195873912710321944524640851403566975435601 : Int) * 11308849429992958032108840809314969235884166234961 := rfl
  have hBridge19 : (q11EdgeS001G023082P08LogP1 * (q11EdgeS001G023082P08LogY ^ 2)) = q11EdgeS001G023082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 1 q11EdgeS001G023082P08LogP1 q11EdgeS001G023082P08LogP2 q11EdgeS001G023082P08LogP1_exact hBridge19
theorem q11EdgeS001G023082P08LogP3_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P08LogP3 := by
  have hBridge1 : q11EdgeS001G023082P08LogP3 = N3.frac (2372854423260003791137773010075919668503918845831888441319345052117849) (38030114470392569709065363326356432545767985150814270424700813642302942041) := rfl
  have hBridge2 : q11EdgeS001G023082P08LogP2 = N3.frac (17790195873912710321944524640851403566975435601) (11308849429992958032108840809314969235884166234961) := rfl
  have hBridge3 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt4 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge8 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge10 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge9.trans hBridge8
  have hInt11 : (11308849429992958032108840809314969235884166234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38030114470392569709065363326356432545767985150814270424700813642302942041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17790195873912710321944524640851403566975435601 : Int) * (133379893064557186733449 : Int) * (38030114470392569709065363326356432545767985150814270424700813642302942041 : Int) = (2372854423260003791137773010075919668503918845831888441319345052117849 : Int) * 11308849429992958032108840809314969235884166234961 * 3362863278516234598438281 := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogP2 * (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (2372854423260003791137773010075919668503918845831888441319345052117849) (38030114470392569709065363326356432545767985150814270424700813642302942041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38030114470392569709065363326356432545767985150814270424700813642302942041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38030114470392569709065363326356432545767985150814270424700813642302942041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2372854423260003791137773010075919668503918845831888441319345052117849 : Int) * 38030114470392569709065363326356432545767985150814270424700813642302942041 = (2372854423260003791137773010075919668503918845831888441319345052117849 : Int) * 38030114470392569709065363326356432545767985150814270424700813642302942041 := rfl
  have hBridge19 : (q11EdgeS001G023082P08LogP2 * (q11EdgeS001G023082P08LogY ^ 2)) = q11EdgeS001G023082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 2 q11EdgeS001G023082P08LogP2 q11EdgeS001G023082P08LogP3 q11EdgeS001G023082P08LogP2_exact hBridge19
theorem q11EdgeS001G023082P08LogP4_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P08LogP4 := by
  have hBridge1 : q11EdgeS001G023082P08LogP4 = N3.frac (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201) (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521) := rfl
  have hBridge2 : q11EdgeS001G023082P08LogP3 = N3.frac (2372854423260003791137773010075919668503918845831888441319345052117849) (38030114470392569709065363326356432545767985150814270424700813642302942041) := rfl
  have hBridge3 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt4 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge8 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge10 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge9.trans hBridge8
  have hInt11 : (38030114470392569709065363326356432545767985150814270424700813642302942041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2372854423260003791137773010075919668503918845831888441319345052117849 : Int) * (133379893064557186733449 : Int) * (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 : Int) = (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201 : Int) * 38030114470392569709065363326356432545767985150814270424700813642302942041 * 3362863278516234598438281 := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogP3 * (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201) (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201 : Int) * 127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 = (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201 : Int) * 127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 := rfl
  have hBridge19 : (q11EdgeS001G023082P08LogP3 * (q11EdgeS001G023082P08LogY ^ 2)) = q11EdgeS001G023082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 3 q11EdgeS001G023082P08LogP3 q11EdgeS001G023082P08LogP4 q11EdgeS001G023082P08LogP3_exact hBridge19
theorem q11EdgeS001G023082P08LogP5_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P08LogP5 := by
  have hBridge1 : q11EdgeS001G023082P08LogP5 = N3.frac (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249) (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401) := rfl
  have hBridge2 : q11EdgeS001G023082P08LogP4 = N3.frac (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201) (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521) := rfl
  have hBridge3 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt4 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge8 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge10 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge9.trans hBridge8
  have hInt11 : (127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316491069232180822935237007333026971705107662365579811894916342275613912335140980943698231201 : Int) * (133379893064557186733449 : Int) * (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 : Int) = (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249 : Int) * 127890075430252051790856021758076437184411643835740077837780142899664734197956742780715110258671521 * 3362863278516234598438281 := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogP4 * (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249) (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249 : Int) * 430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 = (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249 : Int) * 430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 := rfl
  have hBridge19 : (q11EdgeS001G023082P08LogP4 * (q11EdgeS001G023082P08LogY ^ 2)) = q11EdgeS001G023082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 4 q11EdgeS001G023082P08LogP4 q11EdgeS001G023082P08LogP5 q11EdgeS001G023082P08LogP4_exact hBridge19
theorem q11EdgeS001G023082P08LogP6_exact : (q11EdgeS001G023082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P08LogP6 := by
  have hBridge1 : q11EdgeS001G023082P08LogP6 = N3.frac (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801) (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681) := rfl
  have hBridge2 : q11EdgeS001G023082P08LogP5 = N3.frac (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249) (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401) := rfl
  have hBridge3 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hInt4 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge8 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge10 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge9.trans hBridge8
  have hInt11 : (430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42213544970075643375644690776856306689649521506585834073003514745390034353813451106699648133180241064688484362142249 : Int) * (133379893064557186733449 : Int) * (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 : Int) = (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801 : Int) * 430076838351065956985601486899978288503639641966143867501216060381922111482950610133425461768414085314891405896764370895401 * 3362863278516234598438281 := rfl
  have hBridge15 : (q11EdgeS001G023082P08LogP5 * (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801) (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801 : Int) * 1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 = (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801 : Int) * 1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 := rfl
  have hBridge19 : (q11EdgeS001G023082P08LogP5 * (q11EdgeS001G023082P08LogY ^ 2)) = q11EdgeS001G023082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08LogY ^ 2) 5 q11EdgeS001G023082P08LogP5 q11EdgeS001G023082P08LogP6 q11EdgeS001G023082P08LogP5_exact hBridge19
def q11EdgeS001G023082P08LogPositive : QI := ⟨((318245709737 : Rat) / 1099511627776), ((159122856645 : Rat) / 549755813888)⟩
theorem q11EdgeS001G023082P08LogPositive_exact : logPos q11EdgeS001G023082P08LogArgument q11EdgeS001G023082P08LogK = q11EdgeS001G023082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P08LogArgument q11EdgeS001G023082P08LogK q11EdgeS001G023082P08LogDown q11EdgeS001G023082P08LogUp q11EdgeS001G023082P08LogY q11EdgeS001G023082P08LogH0 q11EdgeS001G023082P08LogP6 q11EdgeS001G023082P08LogPositive
    q11EdgeS001G023082P08LogDown_exact q11EdgeS001G023082P08LogUp_exact q11EdgeS001G023082P08LogY_exact q11EdgeS001G023082P08LogH0_exact q11EdgeS001G023082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08LogDown = N3.frac (734299507133) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P08LogUp = N3.frac (367149753567) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082P08LogY = N3.frac (-365212120643) (1833811134909) := rfl
  have hBridge7 : q11EdgeS001G023082P08LogH0 = N3.frac (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124) (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795) := rfl
  have hBridge8 : q11EdgeS001G023082P08LogP6 = N3.frac (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801) (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734299507133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734299507132 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833811134909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833811134908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365212120643 : Int) * 1 < (0 : Int) * 1833811134909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365212120642 rfl
  have hBridge16 : q11EdgeS001G023082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082P08LogY) = N3.frac (365212120643) (1833811134909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365212120643) (1833811134909))
  have hInt18 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365212120643 : Int) * (55940768825333919395415787783024737647772503706563914964040923884398708526769929796672590863564471137326595882204938734345124 : Int) * (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) = (-20430246813100024764998628308960915993271715663899785182837706900458201323992092396007030714435487186013812155824337101898075153886794732 : Int) * 1833811134909 * 55193194255053464479818857485497213691300420718988462995989394415680004306978661633789600926946474282077730423418094264909795 := rfl
  have hBridge22 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0) = N3.frac (-20430246813100024764998628308960915993271715663899785182837706900458201323992092396007030714435487186013812155824337101898075153886794732) (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20430246813100024764998628308960915993271715663899785182837706900458201323992092396007030714435487186013812155824337101898075153886794732 : Int) * (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) = (-40860493626200049529997256617921831986543431327799570365675413800916402647984184792014061428870974372027624311648674203796150307773589464 : Int) * 1 * 101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) = N3.frac (-40860493626200049529997256617921831986543431327799570365675413800916402647984184792014061428870974372027624311648674203796150307773589464) (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2652221984943382951425078064996276333908020026311166184252143127055739010269461710896077917355338369650952656998147806452255569505372496930933366687525780578029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365212120643 : Int) * (5630438113984565220663667750063353793257857277880847063901376800063943920460204227389430730308467234348375940125553568078969694080184386801 : Int) * (2652221984943382951425078064996276333908020026311166184252143127055739010269461710896077917355338369650952656998147806452255569505372496930933366687525780578029 : Int) = (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * 1833811134909 * 1446289606631162322846574839003425859477798284567426747655657004772415561596942493754352562750135363782276834687414523965582906762228020524205245681 := rfl
  have hBridge32 : ((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) = N3.frac (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043) (2652221984943382951425078064996276333908020026311166184252143127055739010269461710896077917355338369650952656998147806452255569505372496930933366687525780578029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833811134909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365212120643 : Int) * (-365212120643 : Int) * (3362863278516234598438281 : Int) = (133379893064557186733449 : Int) * 1833811134909 * 1833811134909 := rfl
  have hBridge37 : (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) = N3.frac (133379893064557186733449) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082P08LogY ^ 2) = (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogY) := pow_two q11EdgeS001G023082P08LogY
  have hBridge39 : (q11EdgeS001G023082P08LogY ^ 2) = N3.frac (133379893064557186733449) (3362863278516234598438281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3362863278516234598438281 - (133379893064557186733449 : Int) * 1) * (3362863278516234598438281 : Int) = (3229483385451677411704832 : Int) * 1 * 3362863278516234598438281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2)) = N3.frac (3229483385451677411704832) (3362863278516234598438281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2652221984943382951425078064996276333908020026311166184252143127055739010269461710896077917355338369650952656998147806452255569505372496930933366687525780578029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3362863278516234598438281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2547027971557474721289394162329094547607405704561895851622024647314878481322819067322597331794712997154517051373168427473731513002128651452146850869591029055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3229483385451677411704832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * 3362863278516234598438281 * (2547027971557474721289394162329094547607405704561895851622024647314878481322819067322597331794712997154517051373168427473731513002128651452146850869591029055488 : Int) = (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * 2652221984943382951425078064996276333908020026311166184252143127055739010269461710896077917355338369650952656998147806452255569505372496930933366687525780578029 * (3229483385451677411704832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))) = N3.frac (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043) (2547027971557474721289394162329094547607405704561895851622024647314878481322819067322597331794712997154517051373168427473731513002128651452146850869591029055488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2547027971557474721289394162329094547607405704561895851622024647314878481322819067322597331794712997154517051373168427473731513002128651452146850869591029055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * (1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 : Int) = (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * 1 * 2547027971557474721289394162329094547607405704561895851622024647314878481322819067322597331794712997154517051373168427473731513002128651452146850869591029055488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2)))) = N3.frac (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043) (1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G023082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G023082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G023082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367149753567 : Int) * 1099511627776 - (734299507133 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G023082P08LogUp - q11EdgeS001G023082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734299507133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734299507133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734299507133 : Int) = (1 : Int) * 1099511627776 * (734299507133 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082P08LogUp - q11EdgeS001G023082P08LogDown) / q11EdgeS001G023082P08LogDown) = N3.frac (1) (734299507133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40860493626200049529997256617921831986543431327799570365675413800916402647984184792014061428870974372027624311648674203796150307773589464 : Int) * 1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 - (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * 101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655) * (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) = (-197937428722427967814678955631158632971131481581943705623216722761587213967469813165769387820742408696399818062067221639340416720927880653724642602907547170356627 : Int) * 101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 * 1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) = N3.frac (-197937428722427967814678955631158632971131481581943705623216722761587213967469813165769387820742408696399818062067221639340416720927880653724642602907547170356627) (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-197937428722427967814678955631158632971131481581943705623216722761587213967469813165769387820742408696399818062067221639340416720927880653724642602907547170356627 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440) * (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 : Int) = (13534034090648194902691722833965985543406137433995372840360982222784735920196788710641230101305740304052032623188539392183220166817733650278855440964603239218503135526496228573 : Int) * 490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogK : Rat) * L2.lo)) = N3.frac (13534034090648194902691722833965985543406137433995372840360982222784735920196788710641230101305740304052032623188539392183220166817733650278855440964603239218503135526496228573) (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40860493626200049529997256617921831986543431327799570365675413800916402647984184792014061428870974372027624311648674203796150307773589464 : Int) * 1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 + (2056304243757476418808921342863005936436480252177095493280581954158754377193498502373767380820507532195251627336252214272415793665553103188051788833043 : Int) * 101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655) * (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) = (-197937427139073700121422113148289198966616910525853911446853192935539109265228942726775540992941525464609018271723468590426211731167719531248753148107669768913517 : Int) * 101213894196112492506208938372219375447400917698757411093152861688745775603158547519505604218365912403113143826323292554940175263460533655 * 1273513985778737360644697081164547273803702852280947925811012323657439240661409533661298665897356498577258525686584213736865756501064325726073425434795514527744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) = N3.frac (-197937427139073700121422113148289198966616910525853911446853192935539109265228942726775540992941525464609018271723468590426211731167719531248753148107669768913517) (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734299507133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-197937427139073700121422113148289198966616910525853911446853192935539109265228942726775540992941525464609018271723468590426211731167719531248753148107669768913517 : Int) * 734299507133 + (1 : Int) * 490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440) * (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) = (-197937427138405985000055420234648936616918511766198284219128571121037652650088629990815906096200448740579678772716638426475922560561882727163395822025213684105837 : Int) * 490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 * 734299507133 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogUp - q11EdgeS001G023082P08LogDown) / q11EdgeS001G023082P08LogDown)) = N3.frac (-197937427138405985000055420234648936616918511766198284219128571121037652650088629990815906096200448740579678772716638426475922560561882727163395822025213684105837) (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-197937427138405985000055420234648936616918511766198284219128571121037652650088629990815906096200448740579678772716638426475922560561882727163395822025213684105837 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440) * (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 : Int) = (13534034241712303066059360304310005455940963540256985933212866801363468054903135500913141324926784713449133002724316051654420985142331280669970638826774722416223498074599205667 : Int) * 490302884524813883848208376248350700414425598128164951437239744608114107654642670459599986370482251952244532389334922288693316252909765404538268792396273093181440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogUp - q11EdgeS001G023082P08LogDown) / q11EdgeS001G023082P08LogDown)) + ((q11EdgeS001G023082P08LogK : Rat) * L2.hi)) = N3.frac (13534034241712303066059360304310005455940963540256985933212866801363468054903135500913141324926784713449133002724316051654420985142331280669970638826774722416223498074599205667) (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318245709737 : Int) * 46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 ≤ (13534034090648194902691722833965985543406137433995372840360982222784735920196788710641230101305740304052032623188539392183220166817733650278855440964603239218503135526496228573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19742982651506564275572201405979362640874729018189487335628799132693094271341516506281750801312825295195560758535539789534570568008628825488638366951034152897803056224191643648 rfl
  have hInt115 : (13534034090648194902691722833965985543406137433995372840360982222784735920196788710641230101305740304052032623188539392183220166817733650278855440964603239218503135526496228573 : Int) * 1099511627776 < ((318245709737 : Int)+1) * 46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27015944171614876978872719729765752678799343068923411628036185056160561320112290414685349949656322573174927636138277109640435941096077500475170531249599191102196943775808356351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogK : Rat) * L2.lo))) = N3.frac (318245709737) 1099511627776 := root129_rdn_cert (318245709737 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318245713290 : Int)-1) * 46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 < (13534034241712303066059360304310005455940963540256985933212866801363468054903135500913141324926784713449133002724316051654420985142331280669970638826774722416223498074599205667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28778372158228037424616587977853545543376833418261811459978510329763096557641324365278362904289985921069976960705573069373039959659237731407914743075145742623374501719773806591 rfl
  have hInt119 : (13534034241712303066059360304310005455940963540256985933212866801363468054903135500913141324926784713449133002724316051654420985142331280669970638826774722416223498074599205667 : Int) * 1099511627776 ≤ (318245713290 : Int) * 46758926823121441254444921135745115319674072087112898963664984188853655591453806920967100750969147868370488394673816899175006509104706325963808898200633344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17980554664893403829828333157891569776297238668851087503686473859090559033812482555688737846679161947300511433968243829801966549445468594555894155125487601376625498280226193408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogUp - q11EdgeS001G023082P08LogDown) / q11EdgeS001G023082P08LogDown)) + ((q11EdgeS001G023082P08LogK : Rat) * L2.hi))) = N3.frac (318245713290) 1099511627776 := root129_rup_cert (318245713290 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082P08LogPositive.lo = N3.frac (318245709737) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G023082P08LogPositive.hi = N3.frac (159122856645) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318245709737 : Int) * 1099511627776 = (318245709737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogK : Rat) * L2.lo))) = q11EdgeS001G023082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318245713290 : Int) * 549755813888 = (159122856645 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082P08LogY * q11EdgeS001G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P08LogY) * q11EdgeS001G023082P08LogP6) / ((1 : Rat) - (q11EdgeS001G023082P08LogY ^ 2))))) + ((q11EdgeS001G023082P08LogUp - q11EdgeS001G023082P08LogDown) / q11EdgeS001G023082P08LogDown)) + ((q11EdgeS001G023082P08LogK : Rat) * L2.hi))) = q11EdgeS001G023082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082P08LogValue : QI := ⟨((318245709737 : Rat) / 1099511627776), ((159122856645 : Rat) / 549755813888)⟩
theorem q11EdgeS001G023082P08LogValue_exact : logI q11EdgeS001G023082P08LogArgument = q11EdgeS001G023082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P08LogArgument q11EdgeS001G023082P08LogK q11EdgeS001G023082P08LogPositive q11EdgeS001G023082P08LogValue q11EdgeS001G023082P08LogK_exact q11EdgeS001G023082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08LogArgument = N3.frac (131058326195369270699769462226623881430161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (131058326195369270699769462226623881430161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131058326195369270699769462226623881430160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P08LogPositive.lo = N3.frac (318245709737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P08LogPositive.hi = N3.frac (159122856645) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G023082P08LogValue.lo = N3.frac (318245709737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P08LogValue.hi = N3.frac (159122856645) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318245709737 : Int) * 1099511627776 = (318245709737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P08LogPositive.lo = q11EdgeS001G023082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159122856645 : Int) * 549755813888 = (159122856645 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G023082P08LogPositive.hi = q11EdgeS001G023082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P08AtanMagnitude : Rat := ((360335428044027132119 : Rat) / 34881305762500000000)
def q11EdgeS001G023082P08AtanReduced : Rat := ((34881305762500000000 : Rat) / 360335428044027132119)
def q11EdgeS001G023082P08AtanRatio : Rat := ((34881305762500000000 : Rat) / 360335428044027132119)
def q11EdgeS001G023082P08AtanDown : Rat := ((53217638751 : Rat) / 549755813888)
def q11EdgeS001G023082P08AtanUp : Rat := ((106435277503 : Rat) / 1099511627776)
def q11EdgeS001G023082P08AtanIndex : Nat := 0
theorem q11EdgeS001G023082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P08AtanArgument = q11EdgeS001G023082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P08AtanArgument = N3.frac (360335428044027132119) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (360335428044027132119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360335428044027132119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P08AtanMagnitude = N3.frac (360335428044027132119) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360335428044027132119 : Int) * 34881305762500000000 = (360335428044027132119 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082P08AtanArgument = q11EdgeS001G023082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P08AtanMagnitude = q11EdgeS001G023082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P08AtanMagnitude = N3.frac (360335428044027132119) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (360335428044027132119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325454122281527132118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (360335428044027132119 : Int) = (34881305762500000000 : Int) * 1 * (360335428044027132119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P08AtanMagnitude) = N3.frac (34881305762500000000) (360335428044027132119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P08AtanReduced = N3.frac (34881305762500000000) (360335428044027132119) := rfl
  have hInt14 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 360335428044027132119 = (34881305762500000000 : Int) * 360335428044027132119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P08AtanMagnitude) = q11EdgeS001G023082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P08AtanIndex_exact : atIdx q11EdgeS001G023082P08AtanReduced = q11EdgeS001G023082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P08AtanReduced = N3.frac (34881305762500000000) (360335428044027132119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360335428044027132119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360335428044027132118 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 360335428044027132119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81284981944027132118 rfl
  have hBridge13 : q11EdgeS001G023082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P08AtanIndex]
theorem q11EdgeS001G023082P08AtanRatio_exact : (q11EdgeS001G023082P08AtanReduced - (q11EdgeS001G023082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P08AtanReduced * ((q11EdgeS001G023082P08AtanIndex : Rat) / 4)) = q11EdgeS001G023082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P08AtanReduced = N3.frac (34881305762500000000) (360335428044027132119) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 360335428044027132119) * (360335428044027132119 : Int) = (34881305762500000000 : Int) * 360335428044027132119 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P08AtanReduced - ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (360335428044027132119) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360335428044027132119 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P08AtanReduced * ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P08AtanReduced * ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (360335428044027132119 : Int) = (34881305762500000000 : Int) * 360335428044027132119 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P08AtanReduced - ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P08AtanReduced * ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (360335428044027132119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P08AtanRatio = N3.frac (34881305762500000000) (360335428044027132119) := rfl
  have hInt35 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360335428044027132119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 360335428044027132119 = (34881305762500000000 : Int) * 360335428044027132119 := rfl
  have hBridge38 : ((q11EdgeS001G023082P08AtanReduced - ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P08AtanReduced * ((q11EdgeS001G023082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P08AtanDown_exact : rdn q11EdgeS001G023082P08AtanRatio = q11EdgeS001G023082P08AtanDown := by
  have hBridge1 : q11EdgeS001G023082P08AtanRatio = N3.frac (34881305762500000000) (360335428044027132119) := rfl
  have hInt2 : 0 < (360335428044027132119 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106435277502 : Int) * 360335428044027132119 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210762978497017713262 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((106435277502 : Int)+1) * 360335428044027132119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149572449547009418856 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P08AtanRatio) = N3.frac (106435277502) 1099511627776 := root129_rdn_cert (106435277502 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106435277502 : Int) * 549755813888 = (53217638751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P08AtanRatio) = q11EdgeS001G023082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P08AtanUp_exact : rup q11EdgeS001G023082P08AtanRatio = q11EdgeS001G023082P08AtanUp := by
  have hBridge1 : q11EdgeS001G023082P08AtanRatio = N3.frac (34881305762500000000) (360335428044027132119) := rfl
  have hInt2 : 0 < (360335428044027132119 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106435277503 : Int)-1) * 360335428044027132119 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210762978497017713261 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (106435277503 : Int) * 360335428044027132119 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149572449547009418857 rfl
  have hBridge5 : (rup q11EdgeS001G023082P08AtanRatio) = N3.frac (106435277503) 1099511627776 := root129_rup_cert (106435277503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P08AtanUp = N3.frac (106435277503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106435277503 : Int) * 1099511627776 = (106435277503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P08AtanRatio) = q11EdgeS001G023082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P08AtanH0 : Rat := ((967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G023082P08AtanH1 : Rat := ((3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G023082P08AtanH2 : Rat := ((2111612473503593878394567216619524637359126533565763088597490116104518813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G023082P08AtanH3 : Rat := ((997515352484539651611792797432150127046697492871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G023082P08AtanH4 : Rat := ((3299056950272142798881975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G023082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P08AtanP1 : Rat := ((2832117074231936840001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G023082P08AtanP2 : Rat := ((8020887122156066045366671251897649473680001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G023082P08AtanP3 : Rat := ((22716091369145257552872201075560086412405595938041974252610520001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G023082P08AtanP4 : Rat := ((64334630226369019150950359035223341340352173542969572216085339658300484808041347360001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G023082P08AtanP5 : Rat := ((182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G023082P08AtanP6 : Rat := ((516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G023082P08AtanH6_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 6 0 = q11EdgeS001G023082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P08AtanH5_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 5 1 = q11EdgeS001G023082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2832117074231936840001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH6)) = q11EdgeS001G023082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P08AtanDown ^ 2) 5 0 q11EdgeS001G023082P08AtanH6 q11EdgeS001G023082P08AtanH5 q11EdgeS001G023082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_701d1a6d59f9d6fe : q11EdgeS001G023082P08AtanH4 = N3.frac (3299056950272142798881975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanH4_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 4 2 = q11EdgeS001G023082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH4 = N3.frac (3299056950272142798881975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_701d1a6d59f9d6fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2832117074231936840001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2832117074231936840001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH5) = N3.frac (-2832117074231936840001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2832117074231936840001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299056950272142798881975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH5)) = N3.frac (3299056950272142798881975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299056950272142798881975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299056950272142798881975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH5)) = q11EdgeS001G023082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P08AtanDown ^ 2) 4 1 q11EdgeS001G023082P08AtanH5 q11EdgeS001G023082P08AtanH4 q11EdgeS001G023082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8f2803ab4d1eb7e : q11EdgeS001G023082P08AtanH3 = N3.frac (997515352484539651611792797432150127046697492871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanH3_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 3 3 = q11EdgeS001G023082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH3 = N3.frac (997515352484539651611792797432150127046697492871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8f2803ab4d1eb7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P08AtanH4 = N3.frac (3299056950272142798881975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_701d1a6d59f9d6fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2832117074231936840001 : Int) * (3299056950272142798881975 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1038146168636586379034360722899206995250875775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH4) = N3.frac (-1038146168636586379034360722899206995250875775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1038146168636586379034360722899206995250875775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997515352484539651611792797432150127046697492871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH4)) = N3.frac (997515352484539651611792797432150127046697492871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997515352484539651611792797432150127046697492871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997515352484539651611792797432150127046697492871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH4)) = q11EdgeS001G023082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P08AtanDown ^ 2) 3 2 q11EdgeS001G023082P08AtanH4 q11EdgeS001G023082P08AtanH3 q11EdgeS001G023082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ddcaaacdaf5558e : q11EdgeS001G023082P08AtanH2 = N3.frac (2111612473503593878394567216619524637359126533565763088597490116104518813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanH2_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 2 4 = q11EdgeS001G023082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH2 = N3.frac (2111612473503593878394567216619524637359126533565763088597490116104518813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ddcaaacdaf5558e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P08AtanH3 = N3.frac (997515352484539651611792797432150127046697492871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8f2803ab4d1eb7e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2832117074231936840001 : Int) * (997515352484539651611792797432150127046697492871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2825080261579953627067517792359840399163005972543194078513468965132871 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH3) = N3.frac (-2825080261579953627067517792359840399163005972543194078513468965132871) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2825080261579953627067517792359840399163005972543194078513468965132871 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111612473503593878394567216619524637359126533565763088597490116104518813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH3)) = N3.frac (2111612473503593878394567216619524637359126533565763088597490116104518813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111612473503593878394567216619524637359126533565763088597490116104518813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111612473503593878394567216619524637359126533565763088597490116104518813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH3)) = q11EdgeS001G023082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P08AtanDown ^ 2) 2 3 q11EdgeS001G023082P08AtanH3 q11EdgeS001G023082P08AtanH2 q11EdgeS001G023082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee48f087d7517f54 : q11EdgeS001G023082P08AtanH1 = N3.frac (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanH1_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 1 5 = q11EdgeS001G023082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH1 = N3.frac (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee48f087d7517f54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P08AtanH2 = N3.frac (2111612473503593878394567216619524637359126533565763088597490116104518813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ddcaaacdaf5558e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2832117074231936840001 : Int) * (2111612473503593878394567216619524637359126533565763088597490116104518813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5980333740370661547774252428300496074497163119345873023048682620857357751400625855323875438813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH2) = N3.frac (-5980333740370661547774252428300496074497163119345873023048682620857357751400625855323875438813) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5980333740370661547774252428300496074497163119345873023048682620857357751400625855323875438813 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH2)) = N3.frac (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH2)) = q11EdgeS001G023082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P08AtanDown ^ 2) 1 4 q11EdgeS001G023082P08AtanH2 q11EdgeS001G023082P08AtanH1 q11EdgeS001G023082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73478ca2e13a5877 : q11EdgeS001G023082P08AtanH0 = N3.frac (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanH0_exact : hsum (-q11EdgeS001G023082P08AtanDown ^ 2) 0 6 = q11EdgeS001G023082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge8 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (-2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P08AtanH0 = N3.frac (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73478ca2e13a5877
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P08AtanH1 = N3.frac (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee48f087d7517f54
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2832117074231936840001 : Int) * (3194383252019319193958565355509151496628232108717397210734021995151313061220589574616998699740521 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3015622449894818008097149829310821325179232446699432280979625853116919824486221303294860143368586790677365419797793507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH1) = N3.frac (-3015622449894818008097149829310821325179232446699432280979625853116919824486221303294860143368586790677365419797793507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3015622449894818008097149829310821325179232446699432280979625853116919824486221303294860143368586790677365419797793507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH1)) = N3.frac (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P08AtanDown ^ 2)) * q11EdgeS001G023082P08AtanH1)) = q11EdgeS001G023082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P08AtanDown ^ 2) 0 5 q11EdgeS001G023082P08AtanH1 q11EdgeS001G023082P08AtanH0 q11EdgeS001G023082P08AtanH1_exact hBridge33
theorem q11EdgeS001G023082P08AtanP0_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_abaf25b69e1d6dc0 : q11EdgeS001G023082P08AtanP1 = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanP1_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP1 = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_abaf25b69e1d6dc0
  have hBridge2 : q11EdgeS001G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge10 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2832117074231936840001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08AtanP0 * (q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2832117074231936840001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2832117074231936840001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P08AtanP0 * (q11EdgeS001G023082P08AtanDown ^ 2)) = q11EdgeS001G023082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08AtanDown ^ 2) 0 q11EdgeS001G023082P08AtanP0 q11EdgeS001G023082P08AtanP1 q11EdgeS001G023082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6410454a2fdec6b5 : q11EdgeS001G023082P08AtanP2 = N3.frac (8020887122156066045366671251897649473680001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanP2_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP2 = N3.frac (8020887122156066045366671251897649473680001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6410454a2fdec6b5
  have hBridge2 : q11EdgeS001G023082P08AtanP1 = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_abaf25b69e1d6dc0
  have hBridge3 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge10 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2832117074231936840001 : Int) * (2832117074231936840001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8020887122156066045366671251897649473680001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08AtanP1 * (q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (8020887122156066045366671251897649473680001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8020887122156066045366671251897649473680001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8020887122156066045366671251897649473680001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P08AtanP1 * (q11EdgeS001G023082P08AtanDown ^ 2)) = q11EdgeS001G023082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08AtanDown ^ 2) 1 q11EdgeS001G023082P08AtanP1 q11EdgeS001G023082P08AtanP2 q11EdgeS001G023082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04d891f116a2d6b9 : q11EdgeS001G023082P08AtanP3 = N3.frac (22716091369145257552872201075560086412405595938041974252610520001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanP3_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP3 = N3.frac (22716091369145257552872201075560086412405595938041974252610520001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04d891f116a2d6b9
  have hBridge2 : q11EdgeS001G023082P08AtanP2 = N3.frac (8020887122156066045366671251897649473680001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6410454a2fdec6b5
  have hBridge3 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge10 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8020887122156066045366671251897649473680001 : Int) * (2832117074231936840001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22716091369145257552872201075560086412405595938041974252610520001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08AtanP2 * (q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (22716091369145257552872201075560086412405595938041974252610520001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22716091369145257552872201075560086412405595938041974252610520001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22716091369145257552872201075560086412405595938041974252610520001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P08AtanP2 * (q11EdgeS001G023082P08AtanDown ^ 2)) = q11EdgeS001G023082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08AtanDown ^ 2) 2 q11EdgeS001G023082P08AtanP2 q11EdgeS001G023082P08AtanP3 q11EdgeS001G023082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_070207a5c3537be9 : q11EdgeS001G023082P08AtanP4 = N3.frac (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanP4_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP4 = N3.frac (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_070207a5c3537be9
  have hBridge2 : q11EdgeS001G023082P08AtanP3 = N3.frac (22716091369145257552872201075560086412405595938041974252610520001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04d891f116a2d6b9
  have hBridge3 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge10 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22716091369145257552872201075560086412405595938041974252610520001 : Int) * (2832117074231936840001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08AtanP3 * (q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P08AtanP3 * (q11EdgeS001G023082P08AtanDown ^ 2)) = q11EdgeS001G023082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08AtanDown ^ 2) 3 q11EdgeS001G023082P08AtanP3 q11EdgeS001G023082P08AtanP4 q11EdgeS001G023082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb103bc233b82cd5 : q11EdgeS001G023082P08AtanP5 = N3.frac (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanP5_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP5 = N3.frac (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb103bc233b82cd5
  have hBridge2 : q11EdgeS001G023082P08AtanP4 = N3.frac (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_070207a5c3537be9
  have hBridge3 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge10 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64334630226369019150950359035223341340352173542969572216085339658300484808041347360001 : Int) * (2832117074231936840001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08AtanP4 * (q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P08AtanP4 * (q11EdgeS001G023082P08AtanDown ^ 2)) = q11EdgeS001G023082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08AtanDown ^ 2) 4 q11EdgeS001G023082P08AtanP4 q11EdgeS001G023082P08AtanP5 q11EdgeS001G023082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2604c7e0c04009bd : q11EdgeS001G023082P08AtanP6 = N3.frac (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanP6_exact : (q11EdgeS001G023082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P08AtanP6 = N3.frac (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2604c7e0c04009bd
  have hBridge2 : q11EdgeS001G023082P08AtanP5 = N3.frac (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb103bc233b82cd5
  have hBridge3 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53217638751 : Int) * (53217638751 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2832117074231936840001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P08AtanDown ^ 2) = (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanDown) := pow_two q11EdgeS001G023082P08AtanDown
  have hBridge10 : (q11EdgeS001G023082P08AtanDown ^ 2) = N3.frac (2832117074231936840001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182203204728497754999376344756083470703987536707813069095679626856855729270220491912727073937903015684200001 : Int) * (2832117074231936840001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P08AtanP5 * (q11EdgeS001G023082P08AtanDown ^ 2)) = N3.frac (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P08AtanP5 * (q11EdgeS001G023082P08AtanDown ^ 2)) = q11EdgeS001G023082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P08AtanDown ^ 2) 5 q11EdgeS001G023082P08AtanP5 q11EdgeS001G023082P08AtanP6 q11EdgeS001G023082P08AtanP5_exact hBridge19
def q11EdgeS001G023082P08AtanSeries : QI := ⟨((202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Rat) / (5005 * 2 ^ 507)), ((202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G023082P08AtanShifted : QI := ⟨((202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Rat) / (5005 * 2 ^ 507)), ((202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G023082P08AtanPositive : QI := ⟨((58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G023082P08AtanValue : QI := ⟨((1621004149191 : Rat) / 1099511627776), ((1621004149193 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e762b0e67d877cb0 : q11EdgeS001G023082P08AtanSeries.lo = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54f7c560215c92dc : q11EdgeS001G023082P08AtanSeries.hi = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanSeries_exact : atser q11EdgeS001G023082P08AtanRatio = q11EdgeS001G023082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P08AtanRatio q11EdgeS001G023082P08AtanDown q11EdgeS001G023082P08AtanUp q11EdgeS001G023082P08AtanH0 q11EdgeS001G023082P08AtanP6 q11EdgeS001G023082P08AtanSeries
    q11EdgeS001G023082P08AtanDown_exact q11EdgeS001G023082P08AtanUp_exact q11EdgeS001G023082P08AtanH0_exact q11EdgeS001G023082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08AtanDown = N3.frac (53217638751) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G023082P08AtanUp = N3.frac (106435277503) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P08AtanH0 = N3.frac (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73478ca2e13a5877
  have hBridge7 : q11EdgeS001G023082P08AtanP6 = N3.frac (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2604c7e0c04009bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53217638751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53217638751 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (53217638751 : Int) * (967849810229265149782458398238227822831985543177569173617266323627497664625205048161952660376995734598797948261362152733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (51506681566004937229316777274128103113909836404878388927877279146966026606120314062384353222706350474546701129413159575328481356483 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanH0) = N3.frac (51506681566004937229316777274128103113909836404878388927877279146966026606120314062384353222706350474546701129413159575328481356483) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53217638751 : Int) * (516020807091355661847185635781792411878417849909470670320314164948711468195566944700400566728349240278828923621118763175621040001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) = N3.frac (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) / (13 : Rat)) = N3.frac (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((51506681566004937229316777274128103113909836404878388927877279146966026606120314062384353222706350474546701129413159575328481356483 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanH0) - ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) / (13 : Rat))) = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((51506681566004937229316777274128103113909836404878388927877279146966026606120314062384353222706350474546701129413159575328481356483 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27461408899787224667042038531071688038618642469912348186736296687068753357362507482702711285144959819724016170598869133148122076848138678751 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (202370210990400321704905515440214747378374464530774372964828534801114766197908254321935860370663293795779980677458524515422227169487806280374148861063970911 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanH0) + ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) / (13 : Rat))) = N3.frac (202370210990400321704905515440214747378374464530774372964828534801114766197908254321935860370663293795779980677458524515422227169487806280374148861063970911) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((106435277503 : Int) * 549755813888 - (53217638751 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G023082P08AtanUp - q11EdgeS001G023082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((202370210990400321704905515440214747378374464530774372964828534801114766197908254321935860370663293795779980677458524515422227169487806280374148861063970911 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanH0) + ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P08AtanUp - q11EdgeS001G023082P08AtanDown)) = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P08AtanSeries.lo = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e762b0e67d877cb0
  have hBridge52 : q11EdgeS001G023082P08AtanSeries.hi = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54f7c560215c92dc
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanH0) - ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) / (13 : Rat))) = q11EdgeS001G023082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanH0) + ((q11EdgeS001G023082P08AtanDown * q11EdgeS001G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P08AtanUp - q11EdgeS001G023082P08AtanDown)) = q11EdgeS001G023082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6107acee1f5134d5 : q11EdgeS001G023082P08AtanShifted.lo = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffe7a2baa63ab152 : q11EdgeS001G023082P08AtanShifted.hi = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanShifted_exact : atanS q11EdgeS001G023082P08AtanReduced = q11EdgeS001G023082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P08AtanReduced q11EdgeS001G023082P08AtanRatio q11EdgeS001G023082P08AtanIndex q11EdgeS001G023082P08AtanSeries q11EdgeS001G023082P08AtanShifted
    q11EdgeS001G023082P08AtanIndex_exact q11EdgeS001G023082P08AtanRatio_exact q11EdgeS001G023082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08AtanSeries.lo = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e762b0e67d877cb0
  have hBridge5 : q11EdgeS001G023082P08AtanSeries.hi = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54f7c560215c92dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P08AtanSeries.lo) = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P08AtanSeries.hi) = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P08AtanShifted.lo = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6107acee1f5134d5
  have hBridge17 : q11EdgeS001G023082P08AtanShifted.hi = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffe7a2baa63ab152
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P08AtanSeries.lo) = q11EdgeS001G023082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P08AtanSeries.hi) = q11EdgeS001G023082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_36acac7c62e68f19 : q11EdgeS001G023082P08AtanPositive.lo = N3.frac (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afeea9e7efdfbbcd : q11EdgeS001G023082P08AtanPositive.hi = N3.frac (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P08AtanPositive_exact : atanP q11EdgeS001G023082P08AtanMagnitude = q11EdgeS001G023082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P08AtanMagnitude q11EdgeS001G023082P08AtanReduced q11EdgeS001G023082P08AtanShifted q11EdgeS001G023082P08AtanPositive
    q11EdgeS001G023082P08AtanReduced_exact q11EdgeS001G023082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08AtanMagnitude = N3.frac (360335428044027132119) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (360335428044027132119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325454122281527132118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P08AtanShifted.lo = N3.frac (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6107acee1f5134d5
  have hBridge24 : q11EdgeS001G023082P08AtanShifted.hi = N3.frac (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffe7a2baa63ab152
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (202370210992307591174428408643103528400727345067916918582997258020115020175316089472423278208639628274031052127123433425366397109379373311413557780492435551 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P08AtanShifted.hi) = N3.frac (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (202370210990379176420052679277221125008705539330984636610126702293010979249459211381850691239901612708090419058397337022970866040255282226374975794281332641 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P08AtanShifted.lo) = N3.frac (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P08AtanPositive.lo = N3.frac (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36acac7c62e68f19
  have hBridge46 : q11EdgeS001G023082P08AtanPositive.hi = N3.frac (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afeea9e7efdfbbcd
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P08AtanShifted.hi) = q11EdgeS001G023082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P08AtanShifted.lo) = q11EdgeS001G023082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P08AtanValue_exact : atanI q11EdgeS001G023082P08AtanArgument = q11EdgeS001G023082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P08AtanArgument q11EdgeS001G023082P08AtanMagnitude q11EdgeS001G023082P08AtanPositive q11EdgeS001G023082P08AtanValue
    q11EdgeS001G023082P08AtanMagnitude_exact q11EdgeS001G023082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08AtanArgument = N3.frac (360335428044027132119) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (360335428044027132119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360335428044027132119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P08AtanPositive.lo = N3.frac (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36acac7c62e68f19
  have hBridge10 : q11EdgeS001G023082P08AtanPositive.hi = N3.frac (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afeea9e7efdfbbcd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1621004149191 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3078480225720441324632903932772735578763378740836294370381394360457838211840561203459298054558674805060570377898865120151636923112027242958544081106611749133473697234944 rfl
  have hInt13 : (58969339823190196884569685545772506436799638316306249251576288129933494516539199214696261319431938924655208308184180916715825021116559181888094601330641022882802109733469 : Int) * 1099511627776 < ((1621004149191 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36919859599768303937613225053121145663532259541501447991346811931830124803309331734018159982773235123016060125173493657683158899671557699013890685946188250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P08AtanPositive.lo) = N3.frac (1621004149191) 1099511627776 := root129_rdn_cert (1621004149191 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1621004149193 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3521929209810590622880605721032240180833018033767420384920483299319364735326806583204226880251900500102357404625189515566014616681856716058901747781383023354471207927807 rfl
  have hInt17 : (58969339823226978477222217248979433260035112997660971228376270268166473071446611877218732227508825466024507697612594929597700083977457991406819170696693326216626685912483 : Int) * 1099511627776 ≤ (1621004149193 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36476410615678154639365523264861641061462620248570321976807722992968598279823086354273231157080009427974273098447169262268781206101728225913533019271416976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G023082P08AtanPositive.hi) = N3.frac (1621004149193) 1099511627776 := root129_rup_cert (1621004149193 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P08AtanValue.lo = N3.frac (1621004149191) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082P08AtanValue.hi = N3.frac (1621004149193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621004149191 : Int) * 1099511627776 = (1621004149191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P08AtanPositive.lo) = q11EdgeS001G023082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621004149193 : Int) * 1099511627776 = (1621004149193 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P08AtanPositive.hi) = q11EdgeS001G023082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P08 : EV := ⟨⟨((-450629622277 : Rat) / 549755813888), ((-901259242509 : Rat) / 1099511627776)⟩, ⟨((318245709737 : Rat) / 2199023255552), ((159122856645 : Rat) / 1099511627776)⟩, ⟨((1621004149191 : Rat) / 1099511627776), ((1621004149193 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082P08AtU_exact : edge q11EdgeS001G023082P08U q11EdgeS001G023082Y = q11EdgeS001G023082P08 := by
  refine q11Edge082_exact q11EdgeS001G023082P08U q11EdgeS001G023082Y q11EdgeS001G023082P08LogArgument q11EdgeS001G023082P08AtanArgument q11EdgeS001G023082P08LogValue q11EdgeS001G023082P08AtanValue q11EdgeS001G023082P08
    q11EdgeS001G023082P08LogArgument_exact q11EdgeS001G023082P08AtanArgument_exact q11EdgeS001G023082P08LogValue_exact q11EdgeS001G023082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P08U = N3.frac (360335428044027132119) (313242445333504405000) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (313242445333504405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313242445333504404999 rfl
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (360335428044027132119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360335428044027132119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P08LogValue.lo = N3.frac (318245709737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P08LogValue.hi = N3.frac (159122856645) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318245709737 : Int) * (2199023255552 : Int) = (318245709737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) = N3.frac (318245709737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159122856645 : Int) * (1099511627776 : Int) = (159122856645 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) = N3.frac (159122856645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P08AtanValue.lo = N3.frac (1621004149191) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082P08AtanValue.hi = N3.frac (1621004149193) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318245709737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880777545815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880777545815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360335428044027132119 : Int) * (-1880777545815 : Int) * (137765484382870449412806541312000 : Int) = (-135542156405368575063209116106397 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) - (1 : Rat))) = N3.frac (-135542156405368575063209116106397) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1621004149191 : Int) * (2152585693482350772075102208 : Int) = (353392133563827737582109375 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.lo) = N3.frac (353392133563827737582109375) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-135542156405368575063209116106397 : Int) * 2152585693482350772075102208 + (353392133563827737582109375 : Int) * 137765484382870449412806541312000) * (137765484382870449412806541312000 : Int) = (-112925059857283599857954116106397 : Int) * 137765484382870449412806541312000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.lo)) = N3.frac (-112925059857283599857954116106397) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159122856645 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940388771131 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940388771131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360335428044027132119 : Int) * (-940388771131 : Int) * (344413710957176123532016353280000 : Int) = (-338855390373285549737808590056589 : Int) * 313242445333504405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) - (1 : Rat))) = N3.frac (-338855390373285549737808590056589) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1621004149193 : Int) * (2152585693482350772075102208 : Int) = (353392133564263753904140625 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.hi) = N3.frac (353392133564263753904140625) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-338855390373285549737808590056589 : Int) * 2152585693482350772075102208 + (353392133564263753904140625 : Int) * 344413710957176123532016353280000) * (344413710957176123532016353280000 : Int) = (-282312649003003349113146090056589 : Int) * 344413710957176123532016353280000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.hi)) = N3.frac (-282312649003003349113146090056589) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137765484382870449412806541312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-901259244554 : Int) * 137765484382870449412806541312000 ≤ (-112925059857283599857954116106397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137581006348323734538847338364928 rfl
  have hInt80 : (-112925059857283599857954116106397 : Int) * 1099511627776 < ((-901259244554 : Int)+1) * 137765484382870449412806541312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184478034546714873959202947071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.lo))) = N3.frac (-901259244554) 1099511627776 := root129_rdn_cert (-901259244554 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344413710957176123532016353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-901259242509 : Int)-1) * 344413710957176123532016353280000 < (-282312649003003349113146090056589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275884246948380811455294588583935 rfl
  have hInt84 : (-282312649003003349113146090056589 : Int) * 1099511627776 ≤ (-901259242509 : Int) * 344413710957176123532016353280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68529464008795312076721764696064 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.hi))) = N3.frac (-901259242509) 1099511627776 := root129_rup_cert (-901259242509 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P08.g.lo = N3.frac (-450629622277) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-901259244554 : Int) * 549755813888 = (-450629622277 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.lo))) = q11EdgeS001G023082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P08.g.hi = N3.frac (-901259242509) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-901259242509 : Int) * 1099511627776 = (-901259242509 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P08AtanValue.hi))) = q11EdgeS001G023082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P08.l.lo = N3.frac (318245709737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318245709737 : Int) * 2199023255552 = (318245709737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.lo) = q11EdgeS001G023082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P08.l.hi = N3.frac (159122856645) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159122856645 : Int) * 1099511627776 = (159122856645 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P08LogValue.hi) = q11EdgeS001G023082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P08.a.lo = N3.frac (1621004149191) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1621004149191 : Int) * 1099511627776 = (1621004149191 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082P08AtanValue.lo = q11EdgeS001G023082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P08.a.hi = N3.frac (1621004149193) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1621004149193 : Int) * 1099511627776 = (1621004149193 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082P08AtanValue.hi = q11EdgeS001G023082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P08_exact : edge (q11EdgeS001G023082X - pinnedEdge 8) q11EdgeS001G023082Y = q11EdgeS001G023082P08 := by
  rw [q11EdgeS001G023082P08U_exact]
  exact q11EdgeS001G023082P08AtU_exact

end Li2Lean.P0.Q11Data
end
