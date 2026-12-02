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
def q11EdgeS001G023082P00U : Rat := ((673577873377531537119 : Rat) / 313242445333504405000)
def q11EdgeS001G023082P00LogArgument : Rat := ((454923856995494924375009447293434874820161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082P00AtanArgument : Rat := ((673577873377531537119 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082P00U_exact : q11EdgeS001G023082X - pinnedEdge 0 = q11EdgeS001G023082P00U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (8 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (673577873377531537119 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 0) = N3.frac (673577873377531537119) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P00U = N3.frac (673577873377531537119) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673577873377531537119 : Int) * 313242445333504405000 = (673577873377531537119 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 0) = q11EdgeS001G023082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P00LogArgument_exact : q11EdgeS001G023082P00U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P00LogArgument := by
  have hBridge1 : q11EdgeS001G023082P00U = N3.frac (673577873377531537119) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673577873377531537119 : Int) * (673577873377531537119 : Int) * (98120829558513495592165638154404025000000 : Int) = (453707151503797908668603197293434874820161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082P00U * q11EdgeS001G023082P00U) = N3.frac (453707151503797908668603197293434874820161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00U ^ 2) = (q11EdgeS001G023082P00U * q11EdgeS001G023082P00U) := pow_two q11EdgeS001G023082P00U
  have hBridge8 : (q11EdgeS001G023082P00U ^ 2) = N3.frac (453707151503797908668603197293434874820161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453707151503797908668603197293434874820161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (454923856995494924375009447293434874820161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P00U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (454923856995494924375009447293434874820161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P00LogArgument = N3.frac (454923856995494924375009447293434874820161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454923856995494924375009447293434874820161 : Int) * 98120829558513495592165638154404025000000 = (454923856995494924375009447293434874820161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P00U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P00AtanArgument_exact : q11EdgeS001G023082P00U / q11EdgeS001G023082Y = q11EdgeS001G023082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P00U = N3.frac (673577873377531537119) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673577873377531537119 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (673577873377531537119 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P00U / q11EdgeS001G023082Y) = N3.frac (673577873377531537119) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P00AtanArgument = N3.frac (673577873377531537119) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673577873377531537119 : Int) * 34881305762500000000 = (673577873377531537119 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P00U / q11EdgeS001G023082Y) = q11EdgeS001G023082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P00LogK : Int := 2
def q11EdgeS001G023082P00LogDown : Rat := ((1274433962619 : Rat) / 1099511627776)
def q11EdgeS001G023082P00LogUp : Rat := ((318608490655 : Rat) / 274877906944)
def q11EdgeS001G023082P00LogY : Rat := ((174922334843 : Rat) / 2373945590395)
theorem q11EdgeS001G023082P00LogK_exact : logRed q11EdgeS001G023082P00LogArgument = q11EdgeS001G023082P00LogK := by
  have hBridge1 : q11EdgeS001G023082P00LogArgument = N3.frac (454923856995494924375009447293434874820161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (39295528215282014010903470571452571269441 : Int) * 454923856995494924375009447293434874820161 + (-182188362438486243002523851211698873899774 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P00LogArgument.num = (454923856995494924375009447293434874820161 : Int) ∧ q11EdgeS001G023082P00LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (39295528215282014010903470571452571269441) (-182188362438486243002523851211698873899774) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454923856995494924375009447293434874820161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454923856995494924375009447293434874820161 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454923856995494924375009447293434874820161 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454923856995494924375009447293434874820161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (454923856995494924375009447293434874820161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P00LogArgument / pow2z (2 : Int)) = N3.frac (454923856995494924375009447293434874820161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (392483318234053982368662552617616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392483318234053982368662552617616099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454923856995494924375009447293434874820161 : Int) * 3 ≤ (4 : Int) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205161701949731156349621868590159775539517 rfl
  have hBridge42 : (q11EdgeS001G023082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392483318234053982368662552617616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392483318234053982368662552617616099999999 rfl
  have hInt45 : (2 : Int) * 392483318234053982368662552617616100000000 ≤ (454923856995494924375009447293434874820161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579804934518376808387703236645072424460483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454923856995494924375009447293434874820161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G023082P00LogDown_exact : rdn (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK) = q11EdgeS001G023082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogArgument = N3.frac (454923856995494924375009447293434874820161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454923856995494924375009447293434874820161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (454923856995494924375009447293434874820161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK) = N3.frac (454923856995494924375009447293434874820161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392483318234053982368662552617616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274433962619 : Int) * 392483318234053982368662552617616100000000 ≤ (454923856995494924375009447293434874820161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373434939460480189278579343469450472391936 rfl
  have hInt18 : (454923856995494924375009447293434874820161 : Int) * 1099511627776 < ((1274433962619 : Int)+1) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19048378773573793090083209148165627608063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK)) = N3.frac (1274433962619) 1099511627776 := root129_rdn_cert (1274433962619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P00LogDown = N3.frac (1274433962619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274433962619 : Int) * 1099511627776 = (1274433962619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK)) = q11EdgeS001G023082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P00LogUp_exact : rup (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK) = q11EdgeS001G023082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogArgument = N3.frac (454923856995494924375009447293434874820161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454923856995494924375009447293434874820161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (454923856995494924375009447293434874820161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK) = N3.frac (454923856995494924375009447293434874820161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392483318234053982368662552617616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274433962620 : Int)-1) * 392483318234053982368662552617616100000000 < (454923856995494924375009447293434874820161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373434939460480189278579343469450472391935 rfl
  have hInt18 : (454923856995494924375009447293434874820161 : Int) * 1099511627776 ≤ (1274433962620 : Int) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19048378773573793090083209148165627608064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK)) = N3.frac (1274433962620) 1099511627776 := root129_rup_cert (1274433962620 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P00LogUp = N3.frac (318608490655) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274433962620 : Int) * 274877906944 = (318608490655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P00LogArgument / pow2z q11EdgeS001G023082P00LogK)) = q11EdgeS001G023082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P00LogY_exact : logCoordinate q11EdgeS001G023082P00LogDown = q11EdgeS001G023082P00LogY := by
  have hBridge1 : q11EdgeS001G023082P00LogDown = N3.frac (1274433962619) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274433962619 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (174922334843 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P00LogDown - (1 : Rat)) = N3.frac (174922334843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274433962619 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2373945590395 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P00LogDown + (1 : Rat)) = N3.frac (2373945590395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174922334843 : Int) * 1099511627776 * (2373945590395 : Int) = (174922334843 : Int) * 1099511627776 * (2373945590395 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P00LogDown - (1 : Rat)) / (q11EdgeS001G023082P00LogDown + (1 : Rat))) = N3.frac (174922334843) (2373945590395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P00LogDown = ((q11EdgeS001G023082P00LogDown - (1 : Rat)) / (q11EdgeS001G023082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P00LogDown = N3.frac (174922334843) (2373945590395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt23 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174922334843 : Int) * 2373945590395 = (174922334843 : Int) * 2373945590395 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P00LogDown = q11EdgeS001G023082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P00LogH0 : Rat := ((3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612 : Rat) / 3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125)
def q11EdgeS001G023082P00LogH1 : Rat := ((233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463 : Rat) / 699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125)
def q11EdgeS001G023082P00LogH2 : Rat := ((24904389483031578234423699452131427678743381473489242708902822604364378367712 : Rat) / 124038869725353725713727624866421490234091854449819343607009685655556750828125)
def q11EdgeS001G023082P00LogH3 : Rat := ((3157595141467767974190343525382457271361463950100863 : Rat) / 22009809230008039413247074897332177302778350718833125)
def q11EdgeS001G023082P00LogH4 : Rat := ((62267174736756855785328116 : Rat) / 557926148949430646509346475)
def q11EdgeS001G023082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P00LogP1 : Rat := ((30597823226926611834649 : Rat) / 5635617666155865116256025)
def q11EdgeS001G023082P00LogP2 : Rat := ((936226786226249657308277897007459585716953201 : Rat) / 31760186479088079961395490472340804188713348800625)
def q11EdgeS001G023082P00LogP3 : Rat := ((28646501705264397475294408397278413720227346109072753907601083261449 : Rat) / 178988268001953428158337121019367229775024320995410308235223211624180015625)
def q11EdgeS001G023082P00LogP4 : Rat := ((876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401 : Rat) / 1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625)
def q11EdgeS001G023082P00LogP5 : Rat := ((26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249 : Rat) / 5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625)
def q11EdgeS001G023082P00LogP6 : Rat := ((820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601 : Rat) / 32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625)
theorem q11EdgeS001G023082P00LogH6_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 6 0 = q11EdgeS001G023082P00LogH6 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P00LogH5_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 5 1 = q11EdgeS001G023082P00LogH5 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30597823226926611834649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5635617666155865116256025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH6)) = q11EdgeS001G023082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 5 0 q11EdgeS001G023082P00LogH6 q11EdgeS001G023082P00LogH5 q11EdgeS001G023082P00LogH6_exact hBridge32
theorem q11EdgeS001G023082P00LogH4_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 4 2 = q11EdgeS001G023082P00LogH4 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH4 = N3.frac (62267174736756855785328116) (557926148949430646509346475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61991794327714516278816275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30597823226926611834649 : Int) * (1 : Int) * (61991794327714516278816275 : Int) = (30597823226926611834649 : Int) * 5635617666155865116256025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH5) = N3.frac (30597823226926611834649) (61991794327714516278816275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61991794327714516278816275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557926148949430646509346475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61991794327714516278816275 + (30597823226926611834649 : Int) * 9) * (557926148949430646509346475 : Int) = (62267174736756855785328116 : Int) * 9 * 61991794327714516278816275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH5)) = N3.frac (62267174736756855785328116) (557926148949430646509346475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557926148949430646509346475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557926148949430646509346475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62267174736756855785328116 : Int) * 557926148949430646509346475 = (62267174736756855785328116 : Int) * 557926148949430646509346475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH5)) = q11EdgeS001G023082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 4 1 q11EdgeS001G023082P00LogH5 q11EdgeS001G023082P00LogH4 q11EdgeS001G023082P00LogH5_exact hBridge32
theorem q11EdgeS001G023082P00LogH3_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 3 3 = q11EdgeS001G023082P00LogH3 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH3 = N3.frac (3157595141467767974190343525382457271361463950100863) (22009809230008039413247074897332177302778350718833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P00LogH4 = N3.frac (62267174736756855785328116) (557926148949430646509346475) := rfl
  have hInt19 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557926148949430646509346475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3144258461429719916178153556761739614682621531261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30597823226926611834649 : Int) * (62267174736756855785328116 : Int) * (3144258461429719916178153556761739614682621531261875 : Int) = (1905240005435436858884281231531093811263202691284 : Int) * 5635617666155865116256025 * 557926148949430646509346475 := rfl
  have hBridge23 : ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH4) = N3.frac (1905240005435436858884281231531093811263202691284) (3144258461429719916178153556761739614682621531261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3144258461429719916178153556761739614682621531261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22009809230008039413247074897332177302778350718833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3144258461429719916178153556761739614682621531261875 + (1905240005435436858884281231531093811263202691284 : Int) * 7) * (22009809230008039413247074897332177302778350718833125 : Int) = (3157595141467767974190343525382457271361463950100863 : Int) * 7 * 3144258461429719916178153556761739614682621531261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH4)) = N3.frac (3157595141467767974190343525382457271361463950100863) (22009809230008039413247074897332177302778350718833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22009809230008039413247074897332177302778350718833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22009809230008039413247074897332177302778350718833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3157595141467767974190343525382457271361463950100863 : Int) * 22009809230008039413247074897332177302778350718833125 = (3157595141467767974190343525382457271361463950100863 : Int) * 22009809230008039413247074897332177302778350718833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH4)) = q11EdgeS001G023082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 3 2 q11EdgeS001G023082P00LogH4 q11EdgeS001G023082P00LogH3 q11EdgeS001G023082P00LogH4_exact hBridge32
theorem q11EdgeS001G023082P00LogH2_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 2 4 = q11EdgeS001G023082P00LogH2 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH2 = N3.frac (24904389483031578234423699452131427678743381473489242708902822604364378367712) (124038869725353725713727624866421490234091854449819343607009685655556750828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P00LogH3 = N3.frac (3157595141467767974190343525382457271361463950100863) (22009809230008039413247074897332177302778350718833125) := rfl
  have hInt19 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22009809230008039413247074897332177302778350718833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30597823226926611834649 : Int) * (3157595141467767974190343525382457271361463950100863 : Int) * (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) = (96615537960833091678174478847129631925010583525373987500885473253028202087 : Int) * 5635617666155865116256025 * 22009809230008039413247074897332177302778350718833125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH3) = N3.frac (96615537960833091678174478847129631925010583525373987500885473253028202087) (124038869725353725713727624866421490234091854449819343607009685655556750828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124038869725353725713727624866421490234091854449819343607009685655556750828125 + (96615537960833091678174478847129631925010583525373987500885473253028202087 : Int) * 5) * (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) = (24904389483031578234423699452131427678743381473489242708902822604364378367712 : Int) * 5 * 124038869725353725713727624866421490234091854449819343607009685655556750828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH3)) = N3.frac (24904389483031578234423699452131427678743381473489242708902822604364378367712) (124038869725353725713727624866421490234091854449819343607009685655556750828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24904389483031578234423699452131427678743381473489242708902822604364378367712 : Int) * 124038869725353725713727624866421490234091854449819343607009685655556750828125 = (24904389483031578234423699452131427678743381473489242708902822604364378367712 : Int) * 124038869725353725713727624866421490234091854449819343607009685655556750828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH3)) = q11EdgeS001G023082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 2 3 q11EdgeS001G023082P00LogH3 q11EdgeS001G023082P00LogH2 q11EdgeS001G023082P00LogH3_exact hBridge32
theorem q11EdgeS001G023082P00LogH1_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 1 5 = q11EdgeS001G023082P00LogH1 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH1 = N3.frac (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463) (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P00LogH2 = N3.frac (24904389483031578234423699452131427678743381473489242708902822604364378367712) (124038869725353725713727624866421490234091854449819343607009685655556750828125) := rfl
  have hInt19 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124038869725353725713727624866421490234091854449819343607009685655556750828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30597823226926611834649 : Int) * (24904389483031578234423699452131427678743381473489242708902822604364378367712 : Int) * (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) = (762020106976330459422370695183471793389738782498179317905633886602840276485914866992720024264453088 : Int) * 5635617666155865116256025 * 124038869725353725713727624866421490234091854449819343607009685655556750828125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH2) = N3.frac (762020106976330459422370695183471793389738782498179317905633886602840276485914866992720024264453088) (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 + (762020106976330459422370695183471793389738782498179317905633886602840276485914866992720024264453088 : Int) * 3) * (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) = (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463 : Int) * 3 * 699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH2)) = N3.frac (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463) (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463 : Int) * 699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 = (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463 : Int) * 699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH2)) = q11EdgeS001G023082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 1 4 q11EdgeS001G023082P00LogH2 q11EdgeS001G023082P00LogH1 q11EdgeS001G023082P00LogH2_exact hBridge32
theorem q11EdgeS001G023082P00LogH0_exact : hsum (q11EdgeS001G023082P00LogY ^ 2) 0 6 = q11EdgeS001G023082P00LogH0 := by
  have hBridge1 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt2 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge6 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge8 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P00LogH0 = N3.frac (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612) (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P00LogH1 = N3.frac (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463) (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125) := rfl
  have hInt19 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30597823226926611834649 : Int) * (233773901945046116319825723905270760871176710662750765793188140926412119125603556013200292130354687463 : Int) * (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) = (7152972526783396297746215790600983084882590228278934448046790938822589670399923593652935313842981634426163129251187429305487 : Int) * 5635617666155865116256025 * 699035645514209357581210059630261867233360915640757759425847521119427836547352923438622716318270703125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH1) = N3.frac (7152972526783396297746215790600983084882590228278934448046790938822589670399923593652935313842981634426163129251187429305487) (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 + (7152972526783396297746215790600983084882590228278934448046790938822589670399923593652935313842981634426163129251187429305487 : Int) * 1) * (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) = (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612 : Int) * 1 * 3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH1)) = N3.frac (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612) (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612 : Int) * 3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 = (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612 : Int) * 3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P00LogY ^ 2) * q11EdgeS001G023082P00LogH1)) = q11EdgeS001G023082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 0 5 q11EdgeS001G023082P00LogH1 q11EdgeS001G023082P00LogH0 q11EdgeS001G023082P00LogH1_exact hBridge32
theorem q11EdgeS001G023082P00LogP0_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P00LogP0 := by
  have hBridge1 : q11EdgeS001G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P00LogP1_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P00LogP1 := by
  have hBridge1 : q11EdgeS001G023082P00LogP1 = N3.frac (30597823226926611834649) (5635617666155865116256025) := rfl
  have hBridge2 : q11EdgeS001G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt4 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge8 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge10 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30597823226926611834649 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 1 * 5635617666155865116256025 := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogP0 * (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30597823226926611834649 : Int) * 5635617666155865116256025 = (30597823226926611834649 : Int) * 5635617666155865116256025 := rfl
  have hBridge19 : (q11EdgeS001G023082P00LogP0 * (q11EdgeS001G023082P00LogY ^ 2)) = q11EdgeS001G023082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 0 q11EdgeS001G023082P00LogP0 q11EdgeS001G023082P00LogP1 q11EdgeS001G023082P00LogP0_exact hBridge19
theorem q11EdgeS001G023082P00LogP2_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P00LogP2 := by
  have hBridge1 : q11EdgeS001G023082P00LogP2 = N3.frac (936226786226249657308277897007459585716953201) (31760186479088079961395490472340804188713348800625) := rfl
  have hBridge2 : q11EdgeS001G023082P00LogP1 = N3.frac (30597823226926611834649) (5635617666155865116256025) := rfl
  have hBridge3 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt4 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge8 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge10 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge9.trans hBridge8
  have hInt11 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31760186479088079961395490472340804188713348800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30597823226926611834649 : Int) * (30597823226926611834649 : Int) * (31760186479088079961395490472340804188713348800625 : Int) = (936226786226249657308277897007459585716953201 : Int) * 5635617666155865116256025 * 5635617666155865116256025 := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogP1 * (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (936226786226249657308277897007459585716953201) (31760186479088079961395490472340804188713348800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31760186479088079961395490472340804188713348800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31760186479088079961395490472340804188713348800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (936226786226249657308277897007459585716953201 : Int) * 31760186479088079961395490472340804188713348800625 = (936226786226249657308277897007459585716953201 : Int) * 31760186479088079961395490472340804188713348800625 := rfl
  have hBridge19 : (q11EdgeS001G023082P00LogP1 * (q11EdgeS001G023082P00LogY ^ 2)) = q11EdgeS001G023082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 1 q11EdgeS001G023082P00LogP1 q11EdgeS001G023082P00LogP2 q11EdgeS001G023082P00LogP1_exact hBridge19
theorem q11EdgeS001G023082P00LogP3_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P00LogP3 := by
  have hBridge1 : q11EdgeS001G023082P00LogP3 = N3.frac (28646501705264397475294408397278413720227346109072753907601083261449) (178988268001953428158337121019367229775024320995410308235223211624180015625) := rfl
  have hBridge2 : q11EdgeS001G023082P00LogP2 = N3.frac (936226786226249657308277897007459585716953201) (31760186479088079961395490472340804188713348800625) := rfl
  have hBridge3 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt4 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge8 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge10 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge9.trans hBridge8
  have hInt11 : (31760186479088079961395490472340804188713348800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178988268001953428158337121019367229775024320995410308235223211624180015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (936226786226249657308277897007459585716953201 : Int) * (30597823226926611834649 : Int) * (178988268001953428158337121019367229775024320995410308235223211624180015625 : Int) = (28646501705264397475294408397278413720227346109072753907601083261449 : Int) * 31760186479088079961395490472340804188713348800625 * 5635617666155865116256025 := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogP2 * (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (28646501705264397475294408397278413720227346109072753907601083261449) (178988268001953428158337121019367229775024320995410308235223211624180015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178988268001953428158337121019367229775024320995410308235223211624180015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178988268001953428158337121019367229775024320995410308235223211624180015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28646501705264397475294408397278413720227346109072753907601083261449 : Int) * 178988268001953428158337121019367229775024320995410308235223211624180015625 = (28646501705264397475294408397278413720227346109072753907601083261449 : Int) * 178988268001953428158337121019367229775024320995410308235223211624180015625 := rfl
  have hBridge19 : (q11EdgeS001G023082P00LogP2 * (q11EdgeS001G023082P00LogY ^ 2)) = q11EdgeS001G023082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 2 q11EdgeS001G023082P00LogP2 q11EdgeS001G023082P00LogP3 q11EdgeS001G023082P00LogP2_exact hBridge19
theorem q11EdgeS001G023082P00LogP4_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P00LogP4 := by
  have hBridge1 : q11EdgeS001G023082P00LogP4 = N3.frac (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401) (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625) := rfl
  have hBridge2 : q11EdgeS001G023082P00LogP3 = N3.frac (28646501705264397475294408397278413720227346109072753907601083261449) (178988268001953428158337121019367229775024320995410308235223211624180015625) := rfl
  have hBridge3 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt4 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge8 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge10 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge9.trans hBridge8
  have hInt11 : (178988268001953428158337121019367229775024320995410308235223211624180015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28646501705264397475294408397278413720227346109072753907601083261449 : Int) * (30597823226926611834649 : Int) * (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 : Int) = (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401 : Int) * 178988268001953428158337121019367229775024320995410308235223211624180015625 * 5635617666155865116256025 := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogP3 * (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401) (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401 : Int) * 1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 = (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401 : Int) * 1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 := rfl
  have hBridge19 : (q11EdgeS001G023082P00LogP3 * (q11EdgeS001G023082P00LogY ^ 2)) = q11EdgeS001G023082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 3 q11EdgeS001G023082P00LogP3 q11EdgeS001G023082P00LogP4 q11EdgeS001G023082P00LogP3_exact hBridge19
theorem q11EdgeS001G023082P00LogP5_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P00LogP5 := by
  have hBridge1 : q11EdgeS001G023082P00LogP5 = N3.frac (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249) (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625) := rfl
  have hBridge2 : q11EdgeS001G023082P00LogP4 = N3.frac (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401) (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625) := rfl
  have hBridge3 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt4 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge8 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge10 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge9.trans hBridge8
  have hInt11 : (1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876520595247531775041849760852378997933622579372271353417286899522465166201785062424146401 : Int) * (30597823226926611834649 : Int) * (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 : Int) = (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249 : Int) * 1008709445186449289438975555022022896440636241905855352706850679826014194152024420546353126000390625 * 5635617666155865116256025 := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogP4 * (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249) (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249 : Int) * 5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 = (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249 : Int) * 5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 := rfl
  have hBridge19 : (q11EdgeS001G023082P00LogP4 * (q11EdgeS001G023082P00LogY ^ 2)) = q11EdgeS001G023082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 4 q11EdgeS001G023082P00LogP4 q11EdgeS001G023082P00LogP5 q11EdgeS001G023082P00LogP4_exact hBridge19
theorem q11EdgeS001G023082P00LogP6_exact : (q11EdgeS001G023082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P00LogP6 := by
  have hBridge1 : q11EdgeS001G023082P00LogP6 = N3.frac (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601) (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625) := rfl
  have hBridge2 : q11EdgeS001G023082P00LogP5 = N3.frac (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249) (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625) := rfl
  have hBridge3 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hInt4 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge8 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge10 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge9.trans hBridge8
  have hInt11 : (5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26819622228144467322418466702971919615986047766766463116160787545662271460823433555346837375373710914028380448249 : Int) * (30597823226926611834649 : Int) * (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 : Int) = (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601 : Int) * 5684700769311034894317974262654651433370623822947377101575062709914416210812434721586048140763187494782174809895187509765625 * 5635617666155865116256025 := rfl
  have hBridge15 : (q11EdgeS001G023082P00LogP5 * (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601) (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601 : Int) * 32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 = (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601 : Int) * 32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 := rfl
  have hBridge19 : (q11EdgeS001G023082P00LogP5 * (q11EdgeS001G023082P00LogY ^ 2)) = q11EdgeS001G023082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00LogY ^ 2) 5 q11EdgeS001G023082P00LogP5 q11EdgeS001G023082P00LogP6 q11EdgeS001G023082P00LogP5_exact hBridge19
def q11EdgeS001G023082P00LogPositive : QI := ⟨((1686574293185 : Rat) / 1099511627776), ((1686574293187 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P00LogPositive_exact : logPos q11EdgeS001G023082P00LogArgument q11EdgeS001G023082P00LogK = q11EdgeS001G023082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P00LogArgument q11EdgeS001G023082P00LogK q11EdgeS001G023082P00LogDown q11EdgeS001G023082P00LogUp q11EdgeS001G023082P00LogY q11EdgeS001G023082P00LogH0 q11EdgeS001G023082P00LogP6 q11EdgeS001G023082P00LogPositive
    q11EdgeS001G023082P00LogDown_exact q11EdgeS001G023082P00LogUp_exact q11EdgeS001G023082P00LogY_exact q11EdgeS001G023082P00LogH0_exact q11EdgeS001G023082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00LogDown = N3.frac (1274433962619) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P00LogUp = N3.frac (318608490655) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G023082P00LogY = N3.frac (174922334843) (2373945590395) := rfl
  have hBridge7 : q11EdgeS001G023082P00LogH0 = N3.frac (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612) (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125) := rfl
  have hBridge8 : q11EdgeS001G023082P00LogP6 = N3.frac (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601) (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274433962619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274433962618 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2373945590395 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373945590394 rfl
  have hInt15 : (0 : Int) * 2373945590395 ≤ (174922334843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174922334843 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G023082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174922334843 : Int) * (3946650605659330578060102379810274426410724899530811265839565248909513023763417185652784296862731915518473306386616131696883612 : Int) * (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) = (690357338751470174162657977860033986028336583522086101838625119987296477750813876962657030311075106534065175651916997402387660957863292916 : Int) * 2373945590395 * 3939497633132547181762356164019673443325842309302532331391518457970690434093017262059131361548888933884047143257364944267578125 := rfl
  have hBridge21 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0) = N3.frac (690357338751470174162657977860033986028336583522086101838625119987296477750813876962657030311075106534065175651916997402387660957863292916) (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (690357338751470174162657977860033986028336583522086101838625119987296477750813876962657030311075106534065175651916997402387660957863292916 : Int) * (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) = (1380714677502940348325315955720067972056673167044172203677250239974592955501627753925314060622150213068130351303833994804775321915726585832 : Int) * 1 * 9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) = N3.frac (1380714677502940348325315955720067972056673167044172203677250239974592955501627753925314060622150213068130351303833994804775321915726585832) (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76053620285835092289295429720398385707996535017025688492427342258143453844107680831035485871545054043172402139574283464181634024615684305847291104282030029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174922334843 : Int) * (820622059949716032478707837084146849291181221826010499323886902753507122204859031544913492224826094098982146664648735549680166889579601 : Int) * (76053620285835092289295429720398385707996535017025688492427342258143453844107680831035485871545054043172402139574283464181634024615684305847291104282030029296875 : Int) = (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * 2373945590395 * 32036800082339105445450197984295654183127150616240730268385070191154360500150177592518523443707164865100413703188378488245901424286035655625244140625 := rfl
  have hBridge31 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) = N3.frac (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643) (76053620285835092289295429720398385707996535017025688492427342258143453844107680831035485871545054043172402139574283464181634024615684305847291104282030029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2373945590395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (174922334843 : Int) * (174922334843 : Int) * (5635617666155865116256025 : Int) = (30597823226926611834649 : Int) * 2373945590395 * 2373945590395 := rfl
  have hBridge36 : (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) = N3.frac (30597823226926611834649) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G023082P00LogY ^ 2) = (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogY) := pow_two q11EdgeS001G023082P00LogY
  have hBridge38 : (q11EdgeS001G023082P00LogY ^ 2) = N3.frac (30597823226926611834649) (5635617666155865116256025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5635617666155865116256025 - (30597823226926611834649 : Int) * 1) * (5635617666155865116256025 : Int) = (5605019842928938504421376 : Int) * 1 * 5635617666155865116256025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2)) = N3.frac (5605019842928938504421376) (5635617666155865116256025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76053620285835092289295429720398385707996535017025688492427342258143453844107680831035485871545054043172402139574283464181634024615684305847291104282030029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5635617666155865116256025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75640697449843431945095741141726509308089682355635808394704988878672932195536939067591301147328328256491223855702951087787584822563195290190856637644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5605019842928938504421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * 5635617666155865116256025 * (75640697449843431945095741141726509308089682355635808394704988878672932195536939067591301147328328256491223855702951087787584822563195290190856637644800000000000 : Int) = (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * 76053620285835092289295429720398385707996535017025688492427342258143453844107680831035485871545054043172402139574283464181634024615684305847291104282030029296875 * (5605019842928938504421376 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))) = N3.frac (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643) (75640697449843431945095741141726509308089682355635808394704988878672932195536939067591301147328328256491223855702951087787584822563195290190856637644800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75640697449843431945095741141726509308089682355635808394704988878672932195536939067591301147328328256491223855702951087787584822563195290190856637644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * (37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 : Int) = (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * 1 * 75640697449843431945095741141726509308089682355635808394704988878672932195536939067591301147328328256491223855702951087787584822563195290190856637644800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2)))) = N3.frac (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643) (37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G023082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G023082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G023082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G023082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((318608490655 : Int) * 1099511627776 - (1274433962619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G023082P00LogUp - q11EdgeS001G023082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274433962619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274433962619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274433962619 : Int) = (1 : Int) * 1099511627776 * (1274433962619 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G023082P00LogUp - q11EdgeS001G023082P00LogDown) / q11EdgeS001G023082P00LogDown) = N3.frac (1) (1274433962619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8736500555456916389658558101869411825084358312075935869588426215486723668584516462306795282516421913624736355333690850639466047006049056017043941647974400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1380714677502940348325315955720067972056673167044172203677250239974592955501627753925314060622150213068130351303833994804775321915726585832 : Int) * 37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 - (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * 9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375) * (8736500555456916389658558101869411825084358312075935869588426215486723668584516462306795282516421913624736355333690850639466047006049056017043941647974400000000000 : Int) = (1289822194137835289952055947869778489684397643051763632829022972854252872574415561267570447982187494147044853543855218990597203077522412133012008514831772971261939 : Int) * 9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 * 37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) = N3.frac (1289822194137835289952055947869778489684397643051763632829022972854252872574415561267570447982187494147044853543855218990597203077522412133012008514831772971261939) (8736500555456916389658558101869411825084358312075935869588426215486723668584516462306795282516421913624736355333690850639466047006049056017043941647974400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G023082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8736500555456916389658558101869411825084358312075935869588426215486723668584516462306795282516421913624736355333690850639466047006049056017043941647974400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1289822194137835289952055947869778489684397643051763632829022972854252872574415561267570447982187494147044853543855218990597203077522412133012008514831772971261939 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8736500555456916389658558101869411825084358312075935869588426215486723668584516462306795282516421913624736355333690850639466047006049056017043941647974400000000000) * (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 : Int) = (130870934082896003099819416029919621777176075354990945458258449930202374067941557812625998082155539106309488447720227111723009186966587894313477529080826759562173589829979 : Int) * 8736500555456916389658558101869411825084358312075935869588426215486723668584516462306795282516421913624736355333690850639466047006049056017043941647974400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogK : Rat) * L2.lo)) = N3.frac (130870934082896003099819416029919621777176075354990945458258449930202374067941557812625998082155539106309488447720227111723009186966587894313477529080826759562173589829979) (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1380714677502940348325315955720067972056673167044172203677250239974592955501627753925314060622150213068130351303833994804775321915726585832 : Int) * 37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 + (143545126750076647576005995546401427938695458891243268449566569911711151522903671957512057480419507069425981444352621750797711814215164773624337643 : Int) * 9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375) * (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 : Int) = (257964438827580321560122896656191720890868016102294262026206145448855314465942954363914805895726372943520161471224258758804898797754256135174035184191437483050601 : Int) * 9352153034546549832699029980379951128811269293317870316113814077602770696168726700525891033493037341805646415972118366051272022809912109375 * 37820348724921715972547870570863254654044841177817904197352494439336466097768469533795650573664164128245611927851475543893792411281597645095428318822400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) = N3.frac (257964438827580321560122896656191720890868016102294262026206145448855314465942954363914805895726372943520161471224258758804898797754256135174035184191437483050601) (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274433962619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((257964438827580321560122896656191720890868016102294262026206145448855314465942954363914805895726372943520161471224258758804898797754256135174035184191437483050601 : Int) * 1274433962619 + (1 : Int) * 1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000) * (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 : Int) = (257964438828951361694286167985337802347564520823440209673217961020996643985802267216191092485225105760249325794271069210252019367099320071077381139498957483050601 : Int) * 1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 * 1274433962619 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogUp - q11EdgeS001G023082P00LogDown) / q11EdgeS001G023082P00LogDown)) = N3.frac (257964438828951361694286167985337802347564520823440209673217961020996643985802267216191092485225105760249325794271069210252019367099320071077381139498957483050601) (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G023082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((257964438828951361694286167985337802347564520823440209673217961020996643985802267216191092485225105760249325794271069210252019367099320071077381139498957483050601 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000) * (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 : Int) = (130870934082963596054280821236636656492339572203322744669071297087183645738779181125559186185486662813133857256241056905550278390761915725599159455610857155617106733221541 : Int) * 1747300111091383277931711620373882365016871662415187173917685243097344733716903292461359056503284382724947271066738170127893209401209811203408788329594880000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogUp - q11EdgeS001G023082P00LogDown) / q11EdgeS001G023082P00LogDown)) + ((q11EdgeS001G023082P00LogK : Rat) * L2.hi)) = N3.frac (130870934082963596054280821236636656492339572203322744669071297087183645738779181125559186185486662813133857256241056905550278390761915725599159455610857155617106733221541) (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686574293185 : Int) * 85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 ≤ (130870934082896003099819416029919621777176075354990945458258449930202374067941557812625998082155539106309488447720227111723009186966587894313477529080826759562173589829979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37802258250296972243209178359143394645433153557932923368821208120773811380434161948246087775935191232704590638484039532202058391594600002955787878704856830637569373896704 rfl
  have hInt114 : (130870934082896003099819416029919621777176075354990945458258449930202374067941557812625998082155539106309488447720227111723009186966587894313477529080826759562173589829979 : Int) * 1099511627776 < ((1686574293185 : Int)+1) * 85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47515129986586976874550178104425080208906283083433637857628266639838724445586506628968709904889241517536975331571535181073977223698847809710656863951143169362430626103295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogK : Rat) * L2.lo))) = N3.frac (1686574293185) 1099511627776 := root129_rdn_cert (1686574293185 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686574293187 : Int)-1) * 85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 < (130870934082963596054280821236636656492339572203322744669071297087183645738779181125559186185486662813133857256241056905550278390761915725599159455610857155617106733221541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26804109399461703331218430592891849476636057340192119807943550509311753740708977997833204908795506882962250081687704060882403696777186111506703249166366035946321337122815 rfl
  have hInt118 : (130870934082963596054280821236636656492339572203322744669071297087183645738779181125559186185486662813133857256241056905550278390761915725599159455610857155617106733221541 : Int) * 1099511627776 ≤ (1686574293187 : Int) * 85317388236883949117759356463568474854339436641366561226449474760612535826020668577214797680824432750241565970055574713276035615293447812666444742656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58513278837422245786540925870676625377703379301174441418505924251300782085311690579381592772028925867279315888367870652393631918516261701159741493489633964053678662877184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogUp - q11EdgeS001G023082P00LogDown) / q11EdgeS001G023082P00LogDown)) + ((q11EdgeS001G023082P00LogK : Rat) * L2.hi))) = N3.frac (1686574293187) 1099511627776 := root129_rup_cert (1686574293187 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G023082P00LogPositive.lo = N3.frac (1686574293185) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G023082P00LogPositive.hi = N3.frac (1686574293187) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686574293185 : Int) * 1099511627776 = (1686574293185 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogK : Rat) * L2.lo))) = q11EdgeS001G023082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686574293187 : Int) * 1099511627776 = (1686574293187 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P00LogY * q11EdgeS001G023082P00LogP6) / ((1 : Rat) - (q11EdgeS001G023082P00LogY ^ 2))))) + ((q11EdgeS001G023082P00LogUp - q11EdgeS001G023082P00LogDown) / q11EdgeS001G023082P00LogDown)) + ((q11EdgeS001G023082P00LogK : Rat) * L2.hi))) = q11EdgeS001G023082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G023082P00LogValue : QI := ⟨((1686574293185 : Rat) / 1099511627776), ((1686574293187 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P00LogValue_exact : logI q11EdgeS001G023082P00LogArgument = q11EdgeS001G023082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P00LogArgument q11EdgeS001G023082P00LogK q11EdgeS001G023082P00LogPositive q11EdgeS001G023082P00LogValue q11EdgeS001G023082P00LogK_exact q11EdgeS001G023082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00LogArgument = N3.frac (454923856995494924375009447293434874820161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (454923856995494924375009447293434874820161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454923856995494924375009447293434874820160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P00LogPositive.lo = N3.frac (1686574293185) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P00LogPositive.hi = N3.frac (1686574293187) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082P00LogValue.lo = N3.frac (1686574293185) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P00LogValue.hi = N3.frac (1686574293187) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1686574293185 : Int) * 1099511627776 = (1686574293185 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P00LogPositive.lo = q11EdgeS001G023082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1686574293187 : Int) * 1099511627776 = (1686574293187 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082P00LogPositive.hi = q11EdgeS001G023082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P00AtanMagnitude : Rat := ((673577873377531537119 : Rat) / 34881305762500000000)
def q11EdgeS001G023082P00AtanReduced : Rat := ((34881305762500000000 : Rat) / 673577873377531537119)
def q11EdgeS001G023082P00AtanRatio : Rat := ((34881305762500000000 : Rat) / 673577873377531537119)
def q11EdgeS001G023082P00AtanDown : Rat := ((7117291629 : Rat) / 137438953472)
def q11EdgeS001G023082P00AtanUp : Rat := ((56938333033 : Rat) / 1099511627776)
def q11EdgeS001G023082P00AtanIndex : Nat := 0
theorem q11EdgeS001G023082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P00AtanArgument = q11EdgeS001G023082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P00AtanArgument = N3.frac (673577873377531537119) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (673577873377531537119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673577873377531537119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P00AtanMagnitude = N3.frac (673577873377531537119) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673577873377531537119 : Int) * 34881305762500000000 = (673577873377531537119 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082P00AtanArgument = q11EdgeS001G023082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P00AtanMagnitude = q11EdgeS001G023082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P00AtanMagnitude = N3.frac (673577873377531537119) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (673577873377531537119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638696567615031537118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (673577873377531537119 : Int) = (34881305762500000000 : Int) * 1 * (673577873377531537119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P00AtanMagnitude) = N3.frac (34881305762500000000) (673577873377531537119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P00AtanReduced = N3.frac (34881305762500000000) (673577873377531537119) := rfl
  have hInt14 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 673577873377531537119 = (34881305762500000000 : Int) * 673577873377531537119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P00AtanMagnitude) = q11EdgeS001G023082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P00AtanIndex_exact : atIdx q11EdgeS001G023082P00AtanReduced = q11EdgeS001G023082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P00AtanReduced = N3.frac (34881305762500000000) (673577873377531537119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673577873377531537119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673577873377531537118 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 673577873377531537119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394527427277531537118 rfl
  have hBridge13 : q11EdgeS001G023082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P00AtanIndex]
theorem q11EdgeS001G023082P00AtanRatio_exact : (q11EdgeS001G023082P00AtanReduced - (q11EdgeS001G023082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P00AtanReduced * ((q11EdgeS001G023082P00AtanIndex : Rat) / 4)) = q11EdgeS001G023082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P00AtanReduced = N3.frac (34881305762500000000) (673577873377531537119) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 673577873377531537119) * (673577873377531537119 : Int) = (34881305762500000000 : Int) * 673577873377531537119 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P00AtanReduced - ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (673577873377531537119) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673577873377531537119 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P00AtanReduced * ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P00AtanReduced * ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (673577873377531537119 : Int) = (34881305762500000000 : Int) * 673577873377531537119 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P00AtanReduced - ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P00AtanReduced * ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (673577873377531537119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P00AtanRatio = N3.frac (34881305762500000000) (673577873377531537119) := rfl
  have hInt35 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673577873377531537119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 673577873377531537119 = (34881305762500000000 : Int) * 673577873377531537119 := rfl
  have hBridge38 : ((q11EdgeS001G023082P00AtanReduced - ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P00AtanReduced * ((q11EdgeS001G023082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P00AtanDown_exact : rdn q11EdgeS001G023082P00AtanRatio = q11EdgeS001G023082P00AtanDown := by
  have hBridge1 : q11EdgeS001G023082P00AtanRatio = N3.frac (34881305762500000000) (673577873377531537119) := rfl
  have hInt2 : 0 < (673577873377531537119 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56938333032 : Int) * 673577873377531537119 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522526532635508185192 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((56938333032 : Int)+1) * 673577873377531537119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151051340742023351926 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P00AtanRatio) = N3.frac (56938333032) 1099511627776 := root129_rdn_cert (56938333032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56938333032 : Int) * 137438953472 = (7117291629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P00AtanRatio) = q11EdgeS001G023082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P00AtanUp_exact : rup q11EdgeS001G023082P00AtanRatio = q11EdgeS001G023082P00AtanUp := by
  have hBridge1 : q11EdgeS001G023082P00AtanRatio = N3.frac (34881305762500000000) (673577873377531537119) := rfl
  have hInt2 : 0 < (673577873377531537119 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56938333033 : Int)-1) * 673577873377531537119 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522526532635508185191 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (56938333033 : Int) * 673577873377531537119 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151051340742023351927 rfl
  have hBridge5 : (rup q11EdgeS001G023082P00AtanRatio) = N3.frac (56938333033) 1099511627776 := root129_rup_cert (56938333033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P00AtanUp = N3.frac (56938333033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56938333033 : Int) * 1099511627776 = (56938333033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P00AtanRatio) = q11EdgeS001G023082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P00AtanH0 : Rat := ((132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059 : Rat) / (55 * 2 ^ 370))
def q11EdgeS001G023082P00AtanH1 : Rat := ((6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463 : Rat) / (165 * 2 ^ 296))
def q11EdgeS001G023082P00AtanH2 : Rat := ((73998134119110600140711569089431383401411776690382682287476550687779 : Rat) / (55 * 2 ^ 222))
def q11EdgeS001G023082P00AtanH3 : Rat := ((3916762633038873387112161994719836237780504951 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G023082P00AtanH4 : Rat := ((207328222685074288139855 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G023082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P00AtanP1 : Rat := ((50655840132233473641 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G023082P00AtanP2 : Rat := ((2566014139502395384291118431165041796881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G023082P00AtanP3 : Rat := ((129983602027683983281712705575167045393988262408526989513721 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G023082P00AtanP4 : Rat := ((6584428564126218640171097895143011554759251623722155173550073622139709261328161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G023082P00AtanP5 : Rat := ((333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G023082P00AtanP6 : Rat := ((16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G023082P00AtanH6_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 6 0 = q11EdgeS001G023082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P00AtanH5_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 5 1 = q11EdgeS001G023082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-50655840132233473641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH6)) = q11EdgeS001G023082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P00AtanDown ^ 2) 5 0 q11EdgeS001G023082P00AtanH6 q11EdgeS001G023082P00AtanH5 q11EdgeS001G023082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75e33412f052ae2f : q11EdgeS001G023082P00AtanH4 = N3.frac (207328222685074288139855) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanH4_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 4 2 = q11EdgeS001G023082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH4 = N3.frac (207328222685074288139855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_75e33412f052ae2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50655840132233473641 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-50655840132233473641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH5) = N3.frac (-50655840132233473641) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-50655840132233473641 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207328222685074288139855 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH5)) = N3.frac (207328222685074288139855) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207328222685074288139855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207328222685074288139855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH5)) = q11EdgeS001G023082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P00AtanDown ^ 2) 4 1 q11EdgeS001G023082P00AtanH5 q11EdgeS001G023082P00AtanH4 q11EdgeS001G023082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9071f17e34939e42 : q11EdgeS001G023082P00AtanH3 = N3.frac (3916762633038873387112161994719836237780504951) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanH3_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 3 3 = q11EdgeS001G023082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH3 = N3.frac (3916762633038873387112161994719836237780504951) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9071f17e34939e42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P00AtanH4 = N3.frac (207328222685074288139855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_75e33412f052ae2f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50655840132233473641 : Int) * (207328222685074288139855 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1166931700359469399732060180896483896006895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH4) = N3.frac (-1166931700359469399732060180896483896006895) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1166931700359469399732060180896483896006895 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3916762633038873387112161994719836237780504951 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH4)) = N3.frac (3916762633038873387112161994719836237780504951) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3916762633038873387112161994719836237780504951 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3916762633038873387112161994719836237780504951 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH4)) = q11EdgeS001G023082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P00AtanDown ^ 2) 3 2 q11EdgeS001G023082P00AtanH4 q11EdgeS001G023082P00AtanH3 q11EdgeS001G023082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_480076be4edcb26c : q11EdgeS001G023082P00AtanH2 = N3.frac (73998134119110600140711569089431383401411776690382682287476550687779) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanH2_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 2 4 = q11EdgeS001G023082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH2 = N3.frac (73998134119110600140711569089431383401411776690382682287476550687779) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_480076be4edcb26c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P00AtanH3 = N3.frac (3916762633038873387112161994719836237780504951) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9071f17e34939e42
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50655840132233473641 : Int) * (3916762633038873387112161994719836237780504951 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-28343843110731858924544479974520190218074094320778407111675499513 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH3) = N3.frac (-28343843110731858924544479974520190218074094320778407111675499513) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-28343843110731858924544479974520190218074094320778407111675499513 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (73998134119110600140711569089431383401411776690382682287476550687779 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH3)) = N3.frac (73998134119110600140711569089431383401411776690382682287476550687779) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (73998134119110600140711569089431383401411776690382682287476550687779 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (73998134119110600140711569089431383401411776690382682287476550687779 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH3)) = q11EdgeS001G023082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P00AtanDown ^ 2) 2 3 q11EdgeS001G023082P00AtanH3 q11EdgeS001G023082P00AtanH2 q11EdgeS001G023082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4cdbef5ea889e4c : q11EdgeS001G023082P00AtanH1 = N3.frac (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463) (((165 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanH1_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 1 5 = q11EdgeS001G023082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH1 = N3.frac (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e4cdbef5ea889e4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P00AtanH2 = N3.frac (73998134119110600140711569089431383401411776690382682287476550687779) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_480076be4edcb26c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-50655840132233473641 : Int) * (73998134119110600140711569089431383401411776690382682287476550687779 : Int) * (((55 * 2 ^ 296 : Nat) : Int) : Int) = (-3748437652021237820554457028013656010731645942832503787899942791855931029138024817333339 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH2) = N3.frac (-3748437652021237820554457028013656010731645942832503787899942791855931029138024817333339) (((55 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 296 : Nat) : Int) + (-3748437652021237820554457028013656010731645942832503787899942791855931029138024817333339 : Int) * 3) * (((165 * 2 ^ 296 : Nat) : Int) : Int) = (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463 : Int) * 3 * ((55 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH2)) = N3.frac (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463) (((165 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463 : Int) * ((165 * 2 ^ 296 : Nat) : Int) = (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463 : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH2)) = q11EdgeS001G023082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P00AtanDown ^ 2) 1 4 q11EdgeS001G023082P00AtanH2 q11EdgeS001G023082P00AtanH1 q11EdgeS001G023082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b7fbe34aae022fa : q11EdgeS001G023082P00AtanH0 = N3.frac (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059) (((55 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanH0_exact : hsum (-q11EdgeS001G023082P00AtanDown ^ 2) 0 6 = q11EdgeS001G023082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge8 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (-50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P00AtanH0 = N3.frac (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9b7fbe34aae022fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P00AtanH1 = N3.frac (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e4cdbef5ea889e4c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-50655840132233473641 : Int) * (6991065855693732208086118682823196460582227665398158350198032966280117924849055853053428463 : Int) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (-118046104779979236762343127308323696699639473365249047729261288741822229386312270960412409907217074008929881261 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH1) = N3.frac (-118046104779979236762343127308323696699639473365249047729261288741822229386312270960412409907217074008929881261) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 370 : Nat) : Int) + (-118046104779979236762343127308323696699639473365249047729261288741822229386312270960412409907217074008929881261 : Int) * 1) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059 : Int) * 1 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH1)) = N3.frac (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059 : Int) * ((55 * 2 ^ 370 : Nat) : Int) = (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059 : Int) * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P00AtanDown ^ 2)) * q11EdgeS001G023082P00AtanH1)) = q11EdgeS001G023082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P00AtanDown ^ 2) 0 5 q11EdgeS001G023082P00AtanH1 q11EdgeS001G023082P00AtanH0 q11EdgeS001G023082P00AtanH1_exact hBridge33
theorem q11EdgeS001G023082P00AtanP0_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fee8ade685521109 : q11EdgeS001G023082P00AtanP1 = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanP1_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP1 = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fee8ade685521109
  have hBridge2 : q11EdgeS001G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge10 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50655840132233473641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00AtanP0 * (q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50655840132233473641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (50655840132233473641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P00AtanP0 * (q11EdgeS001G023082P00AtanDown ^ 2)) = q11EdgeS001G023082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00AtanDown ^ 2) 0 q11EdgeS001G023082P00AtanP0 q11EdgeS001G023082P00AtanP1 q11EdgeS001G023082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57b58bdab14bd86d : q11EdgeS001G023082P00AtanP2 = N3.frac (2566014139502395384291118431165041796881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanP2_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP2 = N3.frac (2566014139502395384291118431165041796881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_57b58bdab14bd86d
  have hBridge2 : q11EdgeS001G023082P00AtanP1 = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fee8ade685521109
  have hBridge3 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge10 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50655840132233473641 : Int) * (50655840132233473641 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2566014139502395384291118431165041796881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00AtanP1 * (q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (2566014139502395384291118431165041796881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2566014139502395384291118431165041796881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2566014139502395384291118431165041796881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P00AtanP1 * (q11EdgeS001G023082P00AtanDown ^ 2)) = q11EdgeS001G023082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00AtanDown ^ 2) 1 q11EdgeS001G023082P00AtanP1 q11EdgeS001G023082P00AtanP2 q11EdgeS001G023082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aeb4af70e09ea1b3 : q11EdgeS001G023082P00AtanP3 = N3.frac (129983602027683983281712705575167045393988262408526989513721) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanP3_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP3 = N3.frac (129983602027683983281712705575167045393988262408526989513721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aeb4af70e09ea1b3
  have hBridge2 : q11EdgeS001G023082P00AtanP2 = N3.frac (2566014139502395384291118431165041796881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_57b58bdab14bd86d
  have hBridge3 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge10 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2566014139502395384291118431165041796881 : Int) * (50655840132233473641 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (129983602027683983281712705575167045393988262408526989513721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00AtanP2 * (q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (129983602027683983281712705575167045393988262408526989513721) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129983602027683983281712705575167045393988262408526989513721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (129983602027683983281712705575167045393988262408526989513721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P00AtanP2 * (q11EdgeS001G023082P00AtanDown ^ 2)) = q11EdgeS001G023082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00AtanDown ^ 2) 2 q11EdgeS001G023082P00AtanP2 q11EdgeS001G023082P00AtanP3 q11EdgeS001G023082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d6165483fcdc5f7c : q11EdgeS001G023082P00AtanP4 = N3.frac (6584428564126218640171097895143011554759251623722155173550073622139709261328161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanP4_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP4 = N3.frac (6584428564126218640171097895143011554759251623722155173550073622139709261328161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d6165483fcdc5f7c
  have hBridge2 : q11EdgeS001G023082P00AtanP3 = N3.frac (129983602027683983281712705575167045393988262408526989513721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aeb4af70e09ea1b3
  have hBridge3 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge10 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129983602027683983281712705575167045393988262408526989513721 : Int) * (50655840132233473641 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (6584428564126218640171097895143011554759251623722155173550073622139709261328161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00AtanP3 * (q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (6584428564126218640171097895143011554759251623722155173550073622139709261328161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6584428564126218640171097895143011554759251623722155173550073622139709261328161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (6584428564126218640171097895143011554759251623722155173550073622139709261328161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P00AtanP3 * (q11EdgeS001G023082P00AtanDown ^ 2)) = q11EdgeS001G023082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00AtanDown ^ 2) 3 q11EdgeS001G023082P00AtanP3 q11EdgeS001G023082P00AtanP4 q11EdgeS001G023082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bedca2c2ad30f6c4 : q11EdgeS001G023082P00AtanP5 = N3.frac (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanP5_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP5 = N3.frac (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bedca2c2ad30f6c4
  have hBridge2 : q11EdgeS001G023082P00AtanP4 = N3.frac (6584428564126218640171097895143011554759251623722155173550073622139709261328161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d6165483fcdc5f7c
  have hBridge3 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge10 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6584428564126218640171097895143011554759251623722155173550073622139709261328161 : Int) * (50655840132233473641 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00AtanP4 * (q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P00AtanP4 * (q11EdgeS001G023082P00AtanDown ^ 2)) = q11EdgeS001G023082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00AtanDown ^ 2) 4 q11EdgeS001G023082P00AtanP4 q11EdgeS001G023082P00AtanP5 q11EdgeS001G023082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_258e858e435c761a : q11EdgeS001G023082P00AtanP6 = N3.frac (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanP6_exact : (q11EdgeS001G023082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P00AtanP6 = N3.frac (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_258e858e435c761a
  have hBridge2 : q11EdgeS001G023082P00AtanP5 = N3.frac (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bedca2c2ad30f6c4
  have hBridge3 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7117291629 : Int) * (7117291629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (50655840132233473641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P00AtanDown ^ 2) = (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanDown) := pow_two q11EdgeS001G023082P00AtanDown
  have hBridge10 : (q11EdgeS001G023082P00AtanDown ^ 2) = N3.frac (50655840132233473641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333539760706489332216956518352768907683459889122625624612874817840675010695178149737480958244504201 : Int) * (50655840132233473641 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P00AtanP5 * (q11EdgeS001G023082P00AtanDown ^ 2)) = N3.frac (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P00AtanP5 * (q11EdgeS001G023082P00AtanDown ^ 2)) = q11EdgeS001G023082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P00AtanDown ^ 2) 5 q11EdgeS001G023082P00AtanP5 q11EdgeS001G023082P00AtanP6 q11EdgeS001G023082P00AtanP5_exact hBridge19
def q11EdgeS001G023082P00AtanSeries : QI := ⟨((230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Rat) / (715 * 2 ^ 481)), ((230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS001G023082P00AtanShifted : QI := ⟨((230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Rat) / (715 * 2 ^ 481)), ((230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS001G023082P00AtanPositive : QI := ⟨((129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153 : Rat) / (13637542724609375 * 2 ^ 481)), ((129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471 : Rat) / (13637542724609375 * 2 ^ 481))⟩
def q11EdgeS001G023082P00AtanValue : QI := ⟨((835110654271 : Rat) / 549755813888), ((13048603973 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_5562ed8cc083391f : q11EdgeS001G023082P00AtanSeries.lo = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7da9848c7fd0cf6 : q11EdgeS001G023082P00AtanSeries.hi = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanSeries_exact : atser q11EdgeS001G023082P00AtanRatio = q11EdgeS001G023082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P00AtanRatio q11EdgeS001G023082P00AtanDown q11EdgeS001G023082P00AtanUp q11EdgeS001G023082P00AtanH0 q11EdgeS001G023082P00AtanP6 q11EdgeS001G023082P00AtanSeries
    q11EdgeS001G023082P00AtanDown_exact q11EdgeS001G023082P00AtanUp_exact q11EdgeS001G023082P00AtanH0_exact q11EdgeS001G023082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00AtanDown = N3.frac (7117291629) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G023082P00AtanUp = N3.frac (56938333033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P00AtanH0 = N3.frac (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9b7fbe34aae022fa
  have hBridge7 : q11EdgeS001G023082P00AtanP6 = N3.frac (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_258e858e435c761a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7117291629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7117291629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (7117291629 : Int) * (132151872157042308157973204083867137685098801681151326070505366227952190065068435264915115179122956280749647967059 : Int) * (((55 * 2 ^ 407 : Nat) : Int) : Int) = (940563413459995393251581095032416192994344139243189460123857306853783428162328539623108746659942652298712443320645888449111 : Int) * 137438953472 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanH0) = N3.frac (940563413459995393251581095032416192994344139243189460123857306853783428162328539623108746659942652298712443320645888449111) (((55 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7117291629 : Int) * (16895736796091331730095999329993537207432114883338619640267346861524121887940808689006110372990625046947907896047265841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) = N3.frac (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) / (13 : Rat)) = N3.frac (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((940563413459995393251581095032416192994344139243189460123857306853783428162328539623108746659942652298712443320645888449111 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanH0) - ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) / (13 : Rat))) = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((940563413459995393251581095032416192994344139243189460123857306853783428162328539623108746659942652298712443320645888449111 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (120251886064608115242074343397752610990556627844952269138089779139565054894616793729753653687536243342120076867600207358486944989 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (230967627214321217524107821119710396323482295509219313379131107066729172297888096316800504118766568548871680120641793807826594509553196224825635707 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanH0) + ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) / (13 : Rat))) = N3.frac (230967627214321217524107821119710396323482295509219313379131107066729172297888096316800504118766568548871680120641793807826594509553196224825635707) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56938333033 : Int) * 137438953472 - (7117291629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G023082P00AtanUp - q11EdgeS001G023082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((230967627214321217524107821119710396323482295509219313379131107066729172297888096316800504118766568548871680120641793807826594509553196224825635707 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 481 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * ((715 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanH0) + ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P00AtanUp - q11EdgeS001G023082P00AtanDown)) = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P00AtanSeries.lo = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5562ed8cc083391f
  have hBridge52 : q11EdgeS001G023082P00AtanSeries.hi = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7da9848c7fd0cf6
  have hInt53 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanH0) - ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) / (13 : Rat))) = q11EdgeS001G023082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanH0) + ((q11EdgeS001G023082P00AtanDown * q11EdgeS001G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P00AtanUp - q11EdgeS001G023082P00AtanDown)) = q11EdgeS001G023082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6cd106c910d1b2bc : q11EdgeS001G023082P00AtanShifted.lo = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_833d26e2bca087c9 : q11EdgeS001G023082P00AtanShifted.hi = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanShifted_exact : atanS q11EdgeS001G023082P00AtanReduced = q11EdgeS001G023082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P00AtanReduced q11EdgeS001G023082P00AtanRatio q11EdgeS001G023082P00AtanIndex q11EdgeS001G023082P00AtanSeries q11EdgeS001G023082P00AtanShifted
    q11EdgeS001G023082P00AtanIndex_exact q11EdgeS001G023082P00AtanRatio_exact q11EdgeS001G023082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00AtanSeries.lo = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5562ed8cc083391f
  have hBridge5 : q11EdgeS001G023082P00AtanSeries.hi = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7da9848c7fd0cf6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * 1) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * 1 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P00AtanSeries.lo) = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * 1) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * 1 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P00AtanSeries.hi) = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P00AtanShifted.lo = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6cd106c910d1b2bc
  have hBridge17 : q11EdgeS001G023082P00AtanShifted.hi = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_833d26e2bca087c9
  have hInt18 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P00AtanSeries.lo) = q11EdgeS001G023082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P00AtanSeries.hi) = q11EdgeS001G023082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a62fdf0c6458c8c4 : q11EdgeS001G023082P00AtanPositive.lo = N3.frac (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a30b2afc6da84978 : q11EdgeS001G023082P00AtanPositive.hi = N3.frac (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P00AtanPositive_exact : atanP q11EdgeS001G023082P00AtanMagnitude = q11EdgeS001G023082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P00AtanMagnitude q11EdgeS001G023082P00AtanReduced q11EdgeS001G023082P00AtanShifted q11EdgeS001G023082P00AtanPositive
    q11EdgeS001G023082P00AtanReduced_exact q11EdgeS001G023082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00AtanMagnitude = N3.frac (673577873377531537119) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (673577873377531537119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638696567615031537118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P00AtanShifted.lo = N3.frac (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6cd106c910d1b2bc
  have hBridge24 : q11EdgeS001G023082P00AtanShifted.hi = N3.frac (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_833d26e2bca087c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 481 : Nat) : Int) - (230967627218381293210602812734888259781606695837835356917345422794082808957373698590246437831096463871218093787641365705861596987853799663610475387 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) = (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153 : Int) * 100000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P00AtanShifted.hi) = N3.frac (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 481 : Nat) : Int) - (230967627214321204296400354012817719695304521756432104417902044121979567108012390964644465710919258275969774491655026174618139073530386791261686917 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) = (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471 : Int) * 200000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P00AtanShifted.lo) = N3.frac (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P00AtanPositive.lo = N3.frac (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a62fdf0c6458c8c4
  have hBridge46 : q11EdgeS001G023082P00AtanPositive.hi = N3.frac (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a30b2afc6da84978
  have hInt47 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) = (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P00AtanShifted.hi) = q11EdgeS001G023082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) = (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P00AtanShifted.lo) = q11EdgeS001G023082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P00AtanValue_exact : atanI q11EdgeS001G023082P00AtanArgument = q11EdgeS001G023082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P00AtanArgument q11EdgeS001G023082P00AtanMagnitude q11EdgeS001G023082P00AtanPositive q11EdgeS001G023082P00AtanValue
    q11EdgeS001G023082P00AtanMagnitude_exact q11EdgeS001G023082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00AtanArgument = N3.frac (673577873377531537119) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (673577873377531537119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673577873377531537119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P00AtanPositive.lo = N3.frac (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a62fdf0c6458c8c4
  have hBridge10 : q11EdgeS001G023082P00AtanPositive.hi = N3.frac (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a30b2afc6da84978
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1670221308542 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) ≤ (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 82213049019505889056912566027600549102062572130105598890333241791041672198921014261469577697837968603811591895534035597451049740726171424494649799904252267593728 rfl
  have hInt13 : (129341600911734468015629897177291221620092781492765432915012857936598444393351633311340336028147586327597302308200325895450668090028264978019833020242427528319153 : Int) * 1099511627776 < ((1670221308542 : Int)+1) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2932909441337557500622301041724474877515357252426687672178096486093825590695853505331068652656292541943270155544979576279621287818869621418950200095747732406271 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P00AtanPositive.lo) = N3.frac (1670221308542) 1099511627776 := root129_rdn_cert (1670221308542 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1670221308544 : Int)-1) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) < (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82213326892732446567602759200849421560461259371679929601566746918734490143515549738276063380513363742824463523294618773353208387219262439017061006530231712874495 rfl
  have hInt17 : (129341600911811908066451639442169110958408375103041166702273788100786024226916473244486305038552908016804541610509177273415378716093356496918820628124105370267471 : Int) * 1099511627776 ≤ (1670221308544 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2932631568110999989932107868475602419116670010852356960944591358401007646101318028524582969980897402930398527784396400377462641325778606896538993469768287125504 rfl
  have hBridge18 : (rup q11EdgeS001G023082P00AtanPositive.hi) = N3.frac (1670221308544) 1099511627776 := root129_rup_cert (1670221308544 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P00AtanValue.lo = N3.frac (835110654271) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G023082P00AtanValue.hi = N3.frac (13048603973) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670221308542 : Int) * 549755813888 = (835110654271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P00AtanPositive.lo) = q11EdgeS001G023082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670221308544 : Int) * 8589934592 = (13048603973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P00AtanPositive.hi) = q11EdgeS001G023082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P00 : EV := ⟨⟨((-91245329849 : Rat) / 274877906944), ((-364981319393 : Rat) / 1099511627776)⟩, ⟨((1686574293185 : Rat) / 2199023255552), ((1686574293187 : Rat) / 2199023255552)⟩, ⟨((835110654271 : Rat) / 549755813888), ((13048603973 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS001G023082P00AtU_exact : edge q11EdgeS001G023082P00U q11EdgeS001G023082Y = q11EdgeS001G023082P00 := by
  refine q11Edge082_exact q11EdgeS001G023082P00U q11EdgeS001G023082Y q11EdgeS001G023082P00LogArgument q11EdgeS001G023082P00AtanArgument q11EdgeS001G023082P00LogValue q11EdgeS001G023082P00AtanValue q11EdgeS001G023082P00
    q11EdgeS001G023082P00LogArgument_exact q11EdgeS001G023082P00AtanArgument_exact q11EdgeS001G023082P00LogValue_exact q11EdgeS001G023082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P00U = N3.frac (673577873377531537119) (313242445333504405000) := rfl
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
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (673577873377531537119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673577873377531537119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P00LogValue.lo = N3.frac (1686574293185) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P00LogValue.hi = N3.frac (1686574293187) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1686574293185 : Int) * (2199023255552 : Int) = (1686574293185 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) = N3.frac (1686574293185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1686574293187 : Int) * (2199023255552 : Int) = (1686574293187 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) = N3.frac (1686574293187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P00AtanValue.lo = N3.frac (835110654271) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G023082P00AtanValue.hi = N3.frac (13048603973) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1686574293185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512448962367 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) - (1 : Rat)) = N3.frac (-512448962367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673577873377531537119 : Int) * (-512448962367 : Int) * (688827421914352247064032706560000 : Int) = (-345174282285686549848450094600673 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) - (1 : Rat))) = N3.frac (-345174282285686549848450094600673) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (835110654271 : Int) * (1076292846741175386037551104 : Int) = (182060937982176109603984375 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.lo) = N3.frac (182060937982176109603984375) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-345174282285686549848450094600673 : Int) * 1076292846741175386037551104 + (182060937982176109603984375 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (-228655281977093839701900094600673 : Int) * 688827421914352247064032706560000 * 1076292846741175386037551104 := rfl
  have hBridge57 : ((q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.lo)) = N3.frac (-228655281977093839701900094600673) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1686574293187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512448962365 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) - (1 : Rat)) = N3.frac (-512448962365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673577873377531537119 : Int) * (-512448962365 : Int) * (137765484382870449412806541312000 : Int) = (-69034856456867878820339006305287 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) - (1 : Rat))) = N3.frac (-69034856456867878820339006305287) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16817075730330865406836736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (13048603973 : Int) * (16817075730330865406836736 : Int) = (2844702155974908090078125 : Int) * 62648489066700881 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.hi) = N3.frac (2844702155974908090078125) (16817075730330865406836736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16817075730330865406836736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-69034856456867878820339006305287 : Int) * 16817075730330865406836736 + (2844702155974908090078125 : Int) * 137765484382870449412806541312000) * (137765484382870449412806541312000 : Int) = (-45731056395121431746419006305287 : Int) * 137765484382870449412806541312000 * 16817075730330865406836736 := rfl
  have hBridge77 : ((q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.hi)) = N3.frac (-45731056395121431746419006305287) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-364981319396 : Int) * 688827421914352247064032706560000 ≤ (-228655281977093839701900094600673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230724005589836922251345502666752 rfl
  have hInt80 : (-228655281977093839701900094600673 : Int) * 1099511627776 < ((-364981319396 : Int)+1) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458103416324515324812687203893247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.lo))) = N3.frac (-364981319396) 1099511627776 := root129_rdn_cert (-364981319396 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137765484382870449412806541312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-364981319393 : Int)-1) * 137765484382870449412806541312000 < (-45731056395121431746419006305287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97538434971019926857010840076287 rfl
  have hInt84 : (-45731056395121431746419006305287 : Int) * 1099511627776 ≤ (-364981319393 : Int) * 137765484382870449412806541312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40227049411850522555795701235712 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.hi))) = N3.frac (-364981319393) 1099511627776 := root129_rup_cert (-364981319393 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P00.g.lo = N3.frac (-91245329849) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-364981319396 : Int) * 274877906944 = (-91245329849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.lo))) = q11EdgeS001G023082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P00.g.hi = N3.frac (-364981319393) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-364981319393 : Int) * 1099511627776 = (-364981319393 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P00AtanValue.hi))) = q11EdgeS001G023082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P00.l.lo = N3.frac (1686574293185) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1686574293185 : Int) * 2199023255552 = (1686574293185 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.lo) = q11EdgeS001G023082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P00.l.hi = N3.frac (1686574293187) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1686574293187 : Int) * 2199023255552 = (1686574293187 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P00LogValue.hi) = q11EdgeS001G023082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P00.a.lo = N3.frac (835110654271) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835110654271 : Int) * 549755813888 = (835110654271 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G023082P00AtanValue.lo = q11EdgeS001G023082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P00.a.hi = N3.frac (13048603973) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (13048603973 : Int) * 8589934592 = (13048603973 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS001G023082P00AtanValue.hi = q11EdgeS001G023082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P00_exact : edge (q11EdgeS001G023082X - pinnedEdge 0) q11EdgeS001G023082Y = q11EdgeS001G023082P00 := by
  rw [q11EdgeS001G023082P00U_exact]
  exact q11EdgeS001G023082P00AtU_exact

end Li2Lean.P0.Q11Data
end
