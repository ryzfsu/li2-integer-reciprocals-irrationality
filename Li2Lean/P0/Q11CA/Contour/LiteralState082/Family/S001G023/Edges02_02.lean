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
def q11EdgeS001G023082P02U : Rat := ((595267262044155435869 : Rat) / 313242445333504405000)
def q11EdgeS001G023082P02LogArgument : Rat := ((355559818753242230532668393872781371785161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082P02AtanArgument : Rat := ((595267262044155435869 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082P02U_exact : q11EdgeS001G023082X - pinnedEdge 2 = q11EdgeS001G023082P02U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (16 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (595267262044155435869 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 2) = N3.frac (595267262044155435869) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P02U = N3.frac (595267262044155435869) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595267262044155435869 : Int) * 313242445333504405000 = (595267262044155435869 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 2) = q11EdgeS001G023082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P02LogArgument_exact : q11EdgeS001G023082P02U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P02LogArgument := by
  have hBridge1 : q11EdgeS001G023082P02U = N3.frac (595267262044155435869) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595267262044155435869 : Int) * (595267262044155435869 : Int) * (98120829558513495592165638154404025000000 : Int) = (354343113261545214826262143872781371785161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082P02U * q11EdgeS001G023082P02U) = N3.frac (354343113261545214826262143872781371785161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02U ^ 2) = (q11EdgeS001G023082P02U * q11EdgeS001G023082P02U) := pow_two q11EdgeS001G023082P02U
  have hBridge8 : (q11EdgeS001G023082P02U ^ 2) = N3.frac (354343113261545214826262143872781371785161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354343113261545214826262143872781371785161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (355559818753242230532668393872781371785161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P02U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (355559818753242230532668393872781371785161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P02LogArgument = N3.frac (355559818753242230532668393872781371785161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355559818753242230532668393872781371785161 : Int) * 98120829558513495592165638154404025000000 = (355559818753242230532668393872781371785161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P02U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P02AtanArgument_exact : q11EdgeS001G023082P02U / q11EdgeS001G023082Y = q11EdgeS001G023082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P02U = N3.frac (595267262044155435869) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595267262044155435869 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (595267262044155435869 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P02U / q11EdgeS001G023082Y) = N3.frac (595267262044155435869) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P02AtanArgument = N3.frac (595267262044155435869) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595267262044155435869 : Int) * 34881305762500000000 = (595267262044155435869 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P02U / q11EdgeS001G023082Y) = q11EdgeS001G023082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P02LogK : Int := 2
def q11EdgeS001G023082P02LogDown : Rat := ((249018325701 : Rat) / 274877906944)
def q11EdgeS001G023082P02LogUp : Rat := ((996073302805 : Rat) / 1099511627776)
def q11EdgeS001G023082P02LogY : Rat := ((-25859581243 : Rat) / 523896232645)
theorem q11EdgeS001G023082P02LogK_exact : logRed q11EdgeS001G023082P02LogArgument = q11EdgeS001G023082P02LogK := by
  have hBridge1 : q11EdgeS001G023082P02LogArgument = N3.frac (355559818753242230532668393872781371785161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19699413474516317578664518369874148895559 : Int) * 355559818753242230532668393872781371785161 + (71384637859866797898080088922542522754895 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P02LogArgument.num = (355559818753242230532668393872781371785161 : Int) ∧ q11EdgeS001G023082P02LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (-19699413474516317578664518369874148895559) (71384637859866797898080088922542522754895) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355559818753242230532668393872781371785161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355559818753242230532668393872781371785161 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355559818753242230532668393872781371785161 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (355559818753242230532668393872781371785161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (355559818753242230532668393872781371785161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P02LogArgument / pow2z (2 : Int)) = N3.frac (355559818753242230532668393872781371785161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (355559818753242230532668393872781371785161 : Int) * 3 ≤ (4 : Int) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503253816676489237876645028852120284644517 rfl
  have hBridge42 : (q11EdgeS001G023082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392483318234053982368662552617616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392483318234053982368662552617616099999999 rfl
  have hInt45 : (2 : Int) * 392483318234053982368662552617616100000000 ≤ (355559818753242230532668393872781371785161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281712819791618726860680076383111915355483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355559818753242230532668393872781371785161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G023082P02LogDown_exact : rdn (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK) = q11EdgeS001G023082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogArgument = N3.frac (355559818753242230532668393872781371785161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355559818753242230532668393872781371785161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (355559818753242230532668393872781371785161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK) = N3.frac (355559818753242230532668393872781371785161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392483318234053982368662552617616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996073302804 : Int) * 392483318234053982368662552617616100000000 ≤ (355559818753242230532668393872781371785161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249348846216381357907046352147065672231936 rfl
  have hInt18 : (355559818753242230532668393872781371785161 : Int) * 1099511627776 < ((996073302804 : Int)+1) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143134472017672624461616200470550427768063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK)) = N3.frac (996073302804) 1099511627776 := root129_rdn_cert (996073302804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P02LogDown = N3.frac (249018325701) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996073302804 : Int) * 274877906944 = (249018325701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK)) = q11EdgeS001G023082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P02LogUp_exact : rup (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK) = q11EdgeS001G023082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogArgument = N3.frac (355559818753242230532668393872781371785161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355559818753242230532668393872781371785161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (355559818753242230532668393872781371785161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK) = N3.frac (355559818753242230532668393872781371785161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392483318234053982368662552617616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996073302805 : Int)-1) * 392483318234053982368662552617616100000000 < (355559818753242230532668393872781371785161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249348846216381357907046352147065672231935 rfl
  have hInt18 : (355559818753242230532668393872781371785161 : Int) * 1099511627776 ≤ (996073302805 : Int) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143134472017672624461616200470550427768064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK)) = N3.frac (996073302805) 1099511627776 := root129_rup_cert (996073302805 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P02LogUp = N3.frac (996073302805) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996073302805 : Int) * 1099511627776 = (996073302805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P02LogArgument / pow2z q11EdgeS001G023082P02LogK)) = q11EdgeS001G023082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P02LogY_exact : logCoordinate q11EdgeS001G023082P02LogDown = q11EdgeS001G023082P02LogY := by
  have hBridge1 : q11EdgeS001G023082P02LogDown = N3.frac (249018325701) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((249018325701 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25859581243 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P02LogDown - (1 : Rat)) = N3.frac (-25859581243) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((249018325701 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (523896232645 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P02LogDown + (1 : Rat)) = N3.frac (523896232645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25859581243 : Int) * 274877906944 * (523896232645 : Int) = (-25859581243 : Int) * 274877906944 * (523896232645 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P02LogDown - (1 : Rat)) / (q11EdgeS001G023082P02LogDown + (1 : Rat))) = N3.frac (-25859581243) (523896232645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P02LogDown = ((q11EdgeS001G023082P02LogDown - (1 : Rat)) / (q11EdgeS001G023082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P02LogDown = N3.frac (-25859581243) (523896232645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt23 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25859581243 : Int) * 523896232645 = (-25859581243 : Int) * 523896232645 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P02LogDown = q11EdgeS001G023082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P02LogH0 : Rat := ((1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612 : Rat) / 1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125)
def q11EdgeS001G023082P02LogH1 : Rat := ((1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663 : Rat) / 3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125)
def q11EdgeS001G023082P02LogH2 : Rat := ((2870724142781932937562859502084838953268165706243272307851877692062873312 : Rat) / 14328637223055072919714782222684714563494717925356973242149152397100828125)
def q11EdgeS001G023082P02LogH3 : Rat := ((7472056388230184871545425308077870310049304590463 : Rat) / 52205268811970908519879249426949098674770354833125)
def q11EdgeS001G023082P02LogH4 : Rat := ((3025158349854433457481716 : Rat) / 27172258995382772405906475)
def q11EdgeS001G023082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P02LogP1 : Rat := ((668717942063317425049 : Rat) / 274467262579623963696025)
def q11EdgeS001G023082P02LogP2 : Rat := ((447183686037398360347022154630835732652401 : Rat) / 75332278227952248946434703357790907178600800625)
def q11EdgeS001G023082P02LogP3 : Rat := ((299039754251217686089243579565366309785556227845191402287392649 : Rat) / 20676244189112659335807766555100598215721093687383799772220999130015625)
def q11EdgeS001G023082P02LogP4 : Rat := ((199973249057994469262073849819603903430166171325996160853082378174599549210691064801 : Rat) / 5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625)
def q11EdgeS001G023082P02LogP5 : Rat := ((133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249 : Rat) / 1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625)
def q11EdgeS001G023082P02LogP6 : Rat := ((89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201 : Rat) / 427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625)
theorem q11EdgeS001G023082P02LogH6_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 6 0 = q11EdgeS001G023082P02LogH6 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P02LogH5_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 5 1 = q11EdgeS001G023082P02LogH5 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (668717942063317425049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274467262579623963696025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH6)) = q11EdgeS001G023082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 5 0 q11EdgeS001G023082P02LogH6 q11EdgeS001G023082P02LogH5 q11EdgeS001G023082P02LogH6_exact hBridge32
theorem q11EdgeS001G023082P02LogH4_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 4 2 = q11EdgeS001G023082P02LogH4 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH4 = N3.frac (3025158349854433457481716) (27172258995382772405906475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3019139888375863600656275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (668717942063317425049 : Int) * (1 : Int) * (3019139888375863600656275 : Int) = (668717942063317425049 : Int) * 274467262579623963696025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH5) = N3.frac (668717942063317425049) (3019139888375863600656275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3019139888375863600656275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27172258995382772405906475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3019139888375863600656275 + (668717942063317425049 : Int) * 9) * (27172258995382772405906475 : Int) = (3025158349854433457481716 : Int) * 9 * 3019139888375863600656275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH5)) = N3.frac (3025158349854433457481716) (27172258995382772405906475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27172258995382772405906475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27172258995382772405906475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3025158349854433457481716 : Int) * 27172258995382772405906475 = (3025158349854433457481716 : Int) * 27172258995382772405906475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH5)) = q11EdgeS001G023082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 4 1 q11EdgeS001G023082P02LogH5 q11EdgeS001G023082P02LogH4 q11EdgeS001G023082P02LogH5_exact hBridge32
theorem q11EdgeS001G023082P02LogH3_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 3 3 = q11EdgeS001G023082P02LogH3 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH3 = N3.frac (7472056388230184871545425308077870310049304590463) (52205268811970908519879249426949098674770354833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P02LogH4 = N3.frac (3025158349854433457481716) (27172258995382772405906475) := rfl
  have hInt19 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27172258995382772405906475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7457895544567272645697035632421299810681479261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (668717942063317425049 : Int) * (3025158349854433457481716 : Int) * (7457895544567272645697035632421299810681479261875 : Int) = (2022977666130317978341382236652928481117904084 : Int) * 274467262579623963696025 * 27172258995382772405906475 := rfl
  have hBridge23 : ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH4) = N3.frac (2022977666130317978341382236652928481117904084) (7457895544567272645697035632421299810681479261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7457895544567272645697035632421299810681479261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52205268811970908519879249426949098674770354833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7457895544567272645697035632421299810681479261875 + (2022977666130317978341382236652928481117904084 : Int) * 7) * (52205268811970908519879249426949098674770354833125 : Int) = (7472056388230184871545425308077870310049304590463 : Int) * 7 * 7457895544567272645697035632421299810681479261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH4)) = N3.frac (7472056388230184871545425308077870310049304590463) (52205268811970908519879249426949098674770354833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52205268811970908519879249426949098674770354833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52205268811970908519879249426949098674770354833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7472056388230184871545425308077870310049304590463 : Int) * 52205268811970908519879249426949098674770354833125 = (7472056388230184871545425308077870310049304590463 : Int) * 52205268811970908519879249426949098674770354833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH4)) = q11EdgeS001G023082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 3 2 q11EdgeS001G023082P02LogH4 q11EdgeS001G023082P02LogH3 q11EdgeS001G023082P02LogH4_exact hBridge32
theorem q11EdgeS001G023082P02LogH2_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 2 4 = q11EdgeS001G023082P02LogH2 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH2 = N3.frac (2870724142781932937562859502084838953268165706243272307851877692062873312) (14328637223055072919714782222684714563494717925356973242149152397100828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P02LogH3 = N3.frac (7472056388230184871545425308077870310049304590463) (52205268811970908519879249426949098674770354833125) := rfl
  have hInt19 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52205268811970908519879249426949098674770354833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (668717942063317425049 : Int) * (7472056388230184871545425308077870310049304590463 : Int) * (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) = (4996698170918353619903057547896040569222121171877659422047212642707687 : Int) * 274467262579623963696025 * 52205268811970908519879249426949098674770354833125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH3) = N3.frac (4996698170918353619903057547896040569222121171877659422047212642707687) (14328637223055072919714782222684714563494717925356973242149152397100828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14328637223055072919714782222684714563494717925356973242149152397100828125 + (4996698170918353619903057547896040569222121171877659422047212642707687 : Int) * 5) * (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) = (2870724142781932937562859502084838953268165706243272307851877692062873312 : Int) * 5 * 14328637223055072919714782222684714563494717925356973242149152397100828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH3)) = N3.frac (2870724142781932937562859502084838953268165706243272307851877692062873312) (14328637223055072919714782222684714563494717925356973242149152397100828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2870724142781932937562859502084838953268165706243272307851877692062873312 : Int) * 14328637223055072919714782222684714563494717925356973242149152397100828125 = (2870724142781932937562859502084838953268165706243272307851877692062873312 : Int) * 14328637223055072919714782222684714563494717925356973242149152397100828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH3)) = q11EdgeS001G023082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 2 3 q11EdgeS001G023082P02LogH3 q11EdgeS001G023082P02LogH2 q11EdgeS001G023082P02LogH3_exact hBridge32
theorem q11EdgeS001G023082P02LogH1_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 1 5 = q11EdgeS001G023082P02LogH1 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH1 = N3.frac (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663) (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P02LogH2 = N3.frac (2870724142781932937562859502084838953268165706243272307851877692062873312) (14328637223055072919714782222684714563494717925356973242149152397100828125) := rfl
  have hInt19 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14328637223055072919714782222684714563494717925356973242149152397100828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (668717942063317425049 : Int) * (2870724142781932937562859502084838953268165706243272307851877692062873312 : Int) * (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) = (1919704740992615209535999714994798967480296194856770304755068636784902895768469987128142392288 : Int) * 274467262579623963696025 * 14328637223055072919714782222684714563494717925356973242149152397100828125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH2) = N3.frac (1919704740992615209535999714994798967480296194856770304755068636784902895768469987128142392288) (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 + (1919704740992615209535999714994798967480296194856770304755068636784902895768469987128142392288 : Int) * 3) * (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) = (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663 : Int) * 3 * 3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH2)) = N3.frac (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663) (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663 : Int) * 3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 = (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663 : Int) * 3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH2)) = q11EdgeS001G023082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 1 4 q11EdgeS001G023082P02LogH2 q11EdgeS001G023082P02LogH1 q11EdgeS001G023082P02LogH2_exact hBridge32
theorem q11EdgeS001G023082P02LogH0_exact : hsum (q11EdgeS001G023082P02LogY ^ 2) 0 6 = q11EdgeS001G023082P02LogH0 := by
  have hBridge1 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt2 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge6 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge8 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P02LogH0 = N3.frac (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612) (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P02LogH1 = N3.frac (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663) (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125) := rfl
  have hInt19 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (668717942063317425049 : Int) * (1312833649777136162234218717629167440978435106793457038937721374753131130818014888515949232626663 : Int) * (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) = (877915416550440499284613797336988618341063295415894006243551930680865255581532314027383276781156042065473799901481487 : Int) * 274467262579623963696025 * 3932741835108430641074048153742517926032864431795800805898898918349038683766739255586463270703125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH1) = N3.frac (877915416550440499284613797336988618341063295415894006243551930680865255581532314027383276781156042065473799901481487) (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 + (877915416550440499284613797336988618341063295415894006243551930680865255581532314027383276781156042065473799901481487 : Int) * 1) * (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) = (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612 : Int) * 1 * 1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH1)) = N3.frac (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612) (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612 : Int) * 1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 = (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612 : Int) * 1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P02LogY ^ 2) * q11EdgeS001G023082P02LogH1)) = q11EdgeS001G023082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 0 5 q11EdgeS001G023082P02LogH1 q11EdgeS001G023082P02LogH0 q11EdgeS001G023082P02LogH1_exact hBridge32
theorem q11EdgeS001G023082P02LogP0_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P02LogP0 := by
  have hBridge1 : q11EdgeS001G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P02LogP1_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P02LogP1 := by
  have hBridge1 : q11EdgeS001G023082P02LogP1 = N3.frac (668717942063317425049) (274467262579623963696025) := rfl
  have hBridge2 : q11EdgeS001G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt4 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge8 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge10 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (668717942063317425049 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 1 * 274467262579623963696025 := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogP0 * (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668717942063317425049 : Int) * 274467262579623963696025 = (668717942063317425049 : Int) * 274467262579623963696025 := rfl
  have hBridge19 : (q11EdgeS001G023082P02LogP0 * (q11EdgeS001G023082P02LogY ^ 2)) = q11EdgeS001G023082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 0 q11EdgeS001G023082P02LogP0 q11EdgeS001G023082P02LogP1 q11EdgeS001G023082P02LogP0_exact hBridge19
theorem q11EdgeS001G023082P02LogP2_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P02LogP2 := by
  have hBridge1 : q11EdgeS001G023082P02LogP2 = N3.frac (447183686037398360347022154630835732652401) (75332278227952248946434703357790907178600800625) := rfl
  have hBridge2 : q11EdgeS001G023082P02LogP1 = N3.frac (668717942063317425049) (274467262579623963696025) := rfl
  have hBridge3 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt4 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge8 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge10 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge9.trans hBridge8
  have hInt11 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75332278227952248946434703357790907178600800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668717942063317425049 : Int) * (668717942063317425049 : Int) * (75332278227952248946434703357790907178600800625 : Int) = (447183686037398360347022154630835732652401 : Int) * 274467262579623963696025 * 274467262579623963696025 := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogP1 * (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (447183686037398360347022154630835732652401) (75332278227952248946434703357790907178600800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75332278227952248946434703357790907178600800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75332278227952248946434703357790907178600800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447183686037398360347022154630835732652401 : Int) * 75332278227952248946434703357790907178600800625 = (447183686037398360347022154630835732652401 : Int) * 75332278227952248946434703357790907178600800625 := rfl
  have hBridge19 : (q11EdgeS001G023082P02LogP1 * (q11EdgeS001G023082P02LogY ^ 2)) = q11EdgeS001G023082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 1 q11EdgeS001G023082P02LogP1 q11EdgeS001G023082P02LogP2 q11EdgeS001G023082P02LogP1_exact hBridge19
theorem q11EdgeS001G023082P02LogP3_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P02LogP3 := by
  have hBridge1 : q11EdgeS001G023082P02LogP3 = N3.frac (299039754251217686089243579565366309785556227845191402287392649) (20676244189112659335807766555100598215721093687383799772220999130015625) := rfl
  have hBridge2 : q11EdgeS001G023082P02LogP2 = N3.frac (447183686037398360347022154630835732652401) (75332278227952248946434703357790907178600800625) := rfl
  have hBridge3 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt4 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge8 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge10 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge9.trans hBridge8
  have hInt11 : (75332278227952248946434703357790907178600800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20676244189112659335807766555100598215721093687383799772220999130015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (447183686037398360347022154630835732652401 : Int) * (668717942063317425049 : Int) * (20676244189112659335807766555100598215721093687383799772220999130015625 : Int) = (299039754251217686089243579565366309785556227845191402287392649 : Int) * 75332278227952248946434703357790907178600800625 * 274467262579623963696025 := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogP2 * (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (299039754251217686089243579565366309785556227845191402287392649) (20676244189112659335807766555100598215721093687383799772220999130015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20676244189112659335807766555100598215721093687383799772220999130015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20676244189112659335807766555100598215721093687383799772220999130015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299039754251217686089243579565366309785556227845191402287392649 : Int) * 20676244189112659335807766555100598215721093687383799772220999130015625 = (299039754251217686089243579565366309785556227845191402287392649 : Int) * 20676244189112659335807766555100598215721093687383799772220999130015625 := rfl
  have hBridge19 : (q11EdgeS001G023082P02LogP2 * (q11EdgeS001G023082P02LogY ^ 2)) = q11EdgeS001G023082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 2 q11EdgeS001G023082P02LogP2 q11EdgeS001G023082P02LogP3 q11EdgeS001G023082P02LogP2_exact hBridge19
theorem q11EdgeS001G023082P02LogP4_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P02LogP4 := by
  have hBridge1 : q11EdgeS001G023082P02LogP4 = N3.frac (199973249057994469262073849819603903430166171325996160853082378174599549210691064801) (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625) := rfl
  have hBridge2 : q11EdgeS001G023082P02LogP3 = N3.frac (299039754251217686089243579565366309785556227845191402287392649) (20676244189112659335807766555100598215721093687383799772220999130015625) := rfl
  have hBridge3 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt4 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge8 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge10 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge9.trans hBridge8
  have hInt11 : (20676244189112659335807766555100598215721093687383799772220999130015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299039754251217686089243579565366309785556227845191402287392649 : Int) * (668717942063317425049 : Int) * (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 : Int) = (199973249057994469262073849819603903430166171325996160853082378174599549210691064801 : Int) * 20676244189112659335807766555100598215721093687383799772220999130015625 * 274467262579623963696025 := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogP3 * (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (199973249057994469262073849819603903430166171325996160853082378174599549210691064801) (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199973249057994469262073849819603903430166171325996160853082378174599549210691064801 : Int) * 5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 = (199973249057994469262073849819603903430166171325996160853082378174599549210691064801 : Int) * 5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 := rfl
  have hBridge19 : (q11EdgeS001G023082P02LogP3 * (q11EdgeS001G023082P02LogY ^ 2)) = q11EdgeS001G023082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 3 q11EdgeS001G023082P02LogP3 q11EdgeS001G023082P02LogP4 q11EdgeS001G023082P02LogP3_exact hBridge19
theorem q11EdgeS001G023082P02LogP5_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P02LogP5 := by
  have hBridge1 : q11EdgeS001G023082P02LogP5 = N3.frac (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249) (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625) := rfl
  have hBridge2 : q11EdgeS001G023082P02LogP4 = N3.frac (199973249057994469262073849819603903430166171325996160853082378174599549210691064801) (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625) := rfl
  have hBridge3 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt4 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge8 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge10 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge9.trans hBridge8
  have hInt11 : (5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199973249057994469262073849819603903430166171325996160853082378174599549210691064801 : Int) * (668717942063317425049 : Int) * (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 : Int) = (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249 : Int) * 5674952143013608428678280164130617497882921258002598565510676649854312674988079733891000390625 * 274467262579623963696025 := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogP4 * (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249) (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249 : Int) * 1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 = (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249 : Int) * 1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 := rfl
  have hBridge19 : (q11EdgeS001G023082P02LogP4 * (q11EdgeS001G023082P02LogY ^ 2)) = q11EdgeS001G023082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 4 q11EdgeS001G023082P02LogP4 q11EdgeS001G023082P02LogP5 q11EdgeS001G023082P02LogP4_exact hBridge19
theorem q11EdgeS001G023082P02LogP6_exact : (q11EdgeS001G023082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P02LogP6 := by
  have hBridge1 : q11EdgeS001G023082P02LogP6 = N3.frac (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201) (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625) := rfl
  have hBridge2 : q11EdgeS001G023082P02LogP5 = N3.frac (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249) (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625) := rfl
  have hBridge3 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hInt4 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge8 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge10 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge9.trans hBridge8
  have hInt11 : (1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133725699577777291341350858165140488881243115133446944344123267149460718602993933644250478147031319600249 : Int) * (668717942063317425049 : Int) * (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 : Int) = (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201 : Int) * 1557588579963315789078248881219595602341695109244624790705214965293518083955562927731321216382239471980094093759765625 * 274467262579623963696025 := rfl
  have hBridge15 : (q11EdgeS001G023082P02LogP5 * (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201) (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201 : Int) * 427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 = (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201 : Int) * 427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 := rfl
  have hBridge19 : (q11EdgeS001G023082P02LogP5 * (q11EdgeS001G023082P02LogY ^ 2)) = q11EdgeS001G023082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02LogY ^ 2) 5 q11EdgeS001G023082P02LogP5 q11EdgeS001G023082P02LogP6 q11EdgeS001G023082P02LogP5_exact hBridge19
def q11EdgeS001G023082P02LogPositive : QI := ⟨((1415614434287 : Rat) / 1099511627776), ((1415614434289 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P02LogPositive_exact : logPos q11EdgeS001G023082P02LogArgument q11EdgeS001G023082P02LogK = q11EdgeS001G023082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P02LogArgument q11EdgeS001G023082P02LogK q11EdgeS001G023082P02LogDown q11EdgeS001G023082P02LogUp q11EdgeS001G023082P02LogY q11EdgeS001G023082P02LogH0 q11EdgeS001G023082P02LogP6 q11EdgeS001G023082P02LogPositive
    q11EdgeS001G023082P02LogDown_exact q11EdgeS001G023082P02LogUp_exact q11EdgeS001G023082P02LogY_exact q11EdgeS001G023082P02LogH0_exact q11EdgeS001G023082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02LogDown = N3.frac (249018325701) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G023082P02LogUp = N3.frac (996073302805) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P02LogY = N3.frac (-25859581243) (523896232645) := rfl
  have hBridge7 : q11EdgeS001G023082P02LogH0 = N3.frac (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612) (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125) := rfl
  have hBridge8 : q11EdgeS001G023082P02LogP6 = N3.frac (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201) (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (249018325701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249018325700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (523896232645 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523896232644 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25859581243 : Int) * 1 < (0 : Int) * 523896232645 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25859581242 rfl
  have hBridge16 : q11EdgeS001G023082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082P02LogY) = N3.frac (25859581243) (523896232645) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25859581243) (523896232645))
  have hInt18 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25859581243 : Int) * (1080286801331128282330511088482516741041135774001940873964957522879088897436786641231832986229673110124270680775419059612 : Int) * (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) = (-27935764304762912361780892870326003250060842952796877269979242597935830609085878605791678705213532048591063495634867409407174057716 : Int) * 523896232645 * 1079408885914577841831226474685179752422794710706524979958713970948408032181205108917805602952891954082205206975517578125 := rfl
  have hBridge22 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0) = N3.frac (-27935764304762912361780892870326003250060842952796877269979242597935830609085878605791678705213532048591063495634867409407174057716) (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27935764304762912361780892870326003250060842952796877269979242597935830609085878605791678705213532048591063495634867409407174057716 : Int) * (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) = (-55871528609525824723561785740652006500121685905593754539958485195871661218171757211583357410427064097182126991269734818814348115432 : Int) * 1 * 565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) = N3.frac (-55871528609525824723561785740652006500121685905593754539958485195871661218171757211583357410427064097182126991269734818814348115432) (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223969345376046390028251938621206376032080695723634248633062043731354094874126501240857295638836253572968195818533064330067845810417967611067735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25859581243 : Int) * (89424774622628666160263569962646863501821890923001024792399955534030677585388201275982488259520266532479841948202330699237201 : Int) * (223969345376046390028251938621206376032080695723634248633062043731354094874126501240857295638836253572968195818533064330067845810417967611067735595703125 : Int) = (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * 523896232645 * 427507073767815011595676557837879231447972298910697483000149096694129167751703142696030630355624502742349159613191981078342663122812744140625 := rfl
  have hBridge32 : ((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) = N3.frac (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843) (223969345376046390028251938621206376032080695723634248633062043731354094874126501240857295638836253572968195818533064330067845810417967611067735595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (523896232645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25859581243 : Int) * (-25859581243 : Int) * (274467262579623963696025 : Int) = (668717942063317425049 : Int) * 523896232645 * 523896232645 := rfl
  have hBridge37 : (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) = N3.frac (668717942063317425049) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082P02LogY ^ 2) = (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogY) := pow_two q11EdgeS001G023082P02LogY
  have hBridge39 : (q11EdgeS001G023082P02LogY ^ 2) = N3.frac (668717942063317425049) (274467262579623963696025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 274467262579623963696025 - (668717942063317425049 : Int) * 1) * (274467262579623963696025 : Int) = (273798544637560646270976 : Int) * 1 * 274467262579623963696025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2)) = N3.frac (273798544637560646270976) (274467262579623963696025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (223969345376046390028251938621206376032080695723634248633062043731354094874126501240857295638836253572968195818533064330067845810417967611067735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274467262579623963696025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (223423661645617196788004796960296719948974818806528266162735005172890685115497147373849273519562917493897701961784975888181339509813259586764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (273798544637560646270976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * 274467262579623963696025 * (223423661645617196788004796960296719948974818806528266162735005172890685115497147373849273519562917493897701961784975888181339509813259586764800000000000 : Int) = (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * 223969345376046390028251938621206376032080695723634248633062043731354094874126501240857295638836253572968195818533064330067845810417967611067735595703125 * (273798544637560646270976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))) = N3.frac (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843) (223423661645617196788004796960296719948974818806528266162735005172890685115497147373849273519562917493897701961784975888181339509813259586764800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (223423661645617196788004796960296719948974818806528266162735005172890685115497147373849273519562917493897701961784975888181339509813259586764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * (111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 : Int) = (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * 1 * 223423661645617196788004796960296719948974818806528266162735005172890685115497147373849273519562917493897701961784975888181339509813259586764800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2)))) = N3.frac (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843) (111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G023082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G023082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G023082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996073302805 : Int) * 274877906944 - (249018325701 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G023082P02LogUp - q11EdgeS001G023082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996073302804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (249018325701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (996073302804 : Int) = (1 : Int) * 1099511627776 * (249018325701 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082P02LogUp - q11EdgeS001G023082P02LogDown) / q11EdgeS001G023082P02LogDown) = N3.frac (1) (996073302804) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5161086584013757245802910809782854230821318314430802948359178619493774826167984104335918218301903394109036915317232943016988942676686296454266880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-55871528609525824723561785740652006500121685905593754539958485195871661218171757211583357410427064097182126991269734818814348115432 : Int) * 111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 - (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * 565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625) * (5161086584013757245802910809782854230821318314430802948359178619493774826167984104335918218301903394109036915317232943016988942676686296454266880000000000 : Int) = (-509918107332133547775144082501782249807448953361703832672001814142083503108424183256319463265395528707294356152389024119563840887819063299293935432153001 : Int) * 565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 * 111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) = N3.frac (-509918107332133547775144082501782249807448953361703832672001814142083503108424183256319463265395528707294356152389024119563840887819063299293935432153001) (5161086584013757245802910809782854230821318314430802948359178619493774826167984104335918218301903394109036915317232943016988942676686296454266880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5161086584013757245802910809782854230821318314430802948359178619493774826167984104335918218301903394109036915317232943016988942676686296454266880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-509918107332133547775144082501782249807448953361703832672001814142083503108424183256319463265395528707294356152389024119563840887819063299293935432153001 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5161086584013757245802910809782854230821318314430802948359178619493774826167984104335918218301903394109036915317232943016988942676686296454266880000000000) * (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 : Int) = (324456402409065270161991532141352276906665599580846003327017014970907953252297748976666504083535576167903029358034324060422644946633850534866885115590835704247579 : Int) * 5161086584013757245802910809782854230821318314430802948359178619493774826167984104335918218301903394109036915317232943016988942676686296454266880000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogK : Rat) * L2.lo)) = N3.frac (324456402409065270161991532141352276906665599580846003327017014970907953252297748976666504083535576167903029358034324060422644946633850534866885115590835704247579) (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-55871528609525824723561785740652006500121685905593754539958485195871661218171757211583357410427064097182126991269734818814348115432 : Int) * 111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 + (2312487224490830658792060645742281042044494666839229257991323859081853758273685260589905419792358000601676371119337568518877397387420843 : Int) * 565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625) * (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 : Int) = (-2549590536660666670506622697745146887105226433874677738803472990986500323550498020465160993884387251000167836692548842623335747305138660775112084172335539 : Int) * 565498248814183936620974238007350134708935960161381083219954377018998945719991278538065248347492782151399636568276133928661962890625 * 111711830822808598394002398480148359974487409403264133081367502586445342557748573686924636759781458746948850980892487944090669754906629793382400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) = N3.frac (-2549590536660666670506622697745146887105226433874677738803472990986500323550498020465160993884387251000167836692548842623335747305138660775112084172335539) (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996073302804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2549590536660666670506622697745146887105226433874677738803472990986500323550498020465160993884387251000167836692548842623335747305138660775112084172335539 : Int) * 996073302804 + (1 : Int) * 25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000) * (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 : Int) = (-2549590536634759508004199329332180262039625484155252944906390424217190900362139039744885348927307603717324108234561493720007409531048856746798484172335539 : Int) * 25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 * 996073302804 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogUp - q11EdgeS001G023082P02LogDown) / q11EdgeS001G023082P02LogDown)) = N3.frac (-2549590536634759508004199329332180262039625484155252944906390424217190900362139039744885348927307603717324108234561493720007409531048856746798484172335539) (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2549590536634759508004199329332180262039625484155252944906390424217190900362139039744885348927307603717324108234561493720007409531048856746798484172335539 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000) * (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 : Int) = (324456402409318280229600242580970133932599665896774663100081778932212002516590460526780270838040946098200947861065600044982236392544190272951270686051737354291941 : Int) * 25805432920068786229014554048914271154106591572154014741795893097468874130839920521679591091509516970545184576586164715084944713383431482271334400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogUp - q11EdgeS001G023082P02LogDown) / q11EdgeS001G023082P02LogDown)) + ((q11EdgeS001G023082P02LogK : Rat) * L2.hi)) = N3.frac (324456402409318280229600242580970133932599665896774663100081778932212002516590460526780270838040946098200947861065600044982236392544190272951270686051737354291941) (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415614434287 : Int) * 252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 ≤ (324456402409065270161991532141352276906665599580846003327017014970907953252297748976666504083535576167903029358034324060422644946633850534866885115590835704247579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113769316069673302039889841172205141195970234514073542614217266663226526923426712801426309212370352215816528933557702057051713079558771798993681165434903597154304 rfl
  have hInt115 : (324456402409065270161991532141352276906665599580846003327017014970907953252297748976666504083535576167903029358034324060422644946633850534866885115590835704247579 : Int) * 1099511627776 < ((1415614434287 : Int)+1) * 252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138236864790373438477830413211723288043351948807743007598633251866742947010556886043100947540652274449663789197166562738699700137076301270062318834565096402845695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogK : Rat) * L2.lo))) = N3.frac (1415614434287) 1099511627776 := root129_rdn_cert (1415614434287 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415614434289 : Int)-1) * 252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 < (324456402409318280229600242580970133932599665896774663100081778932212002516590460526780270838040946098200947861065600044982236392544190272951270686051737354291941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139950646489795588822644124769880213834100235364786375764003830375831562787866996189890926254255759442843658824246870427703403433263977356209996970355668828553215 rfl
  have hInt119 : (324456402409318280229600242580970133932599665896774663100081778932212002516590460526780270838040946098200947861065600044982236392544190272951270686051737354291941 : Int) * 1099511627776 ≤ (1415614434289 : Int) * 252006180860046740517720254383928429239322183321816550212850518529969473933983598844527256753022626665480318130724264795751413216635073069056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112055534370251151695076129614048215405221947957030174448846688154137911146116602654636330498766867222636659306477394368048009783371095712846003029644331171446784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogUp - q11EdgeS001G023082P02LogDown) / q11EdgeS001G023082P02LogDown)) + ((q11EdgeS001G023082P02LogK : Rat) * L2.hi))) = N3.frac (1415614434289) 1099511627776 := root129_rup_cert (1415614434289 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082P02LogPositive.lo = N3.frac (1415614434287) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G023082P02LogPositive.hi = N3.frac (1415614434289) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415614434287 : Int) * 1099511627776 = (1415614434287 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogK : Rat) * L2.lo))) = q11EdgeS001G023082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415614434289 : Int) * 1099511627776 = (1415614434289 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082P02LogY * q11EdgeS001G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P02LogY) * q11EdgeS001G023082P02LogP6) / ((1 : Rat) - (q11EdgeS001G023082P02LogY ^ 2))))) + ((q11EdgeS001G023082P02LogUp - q11EdgeS001G023082P02LogDown) / q11EdgeS001G023082P02LogDown)) + ((q11EdgeS001G023082P02LogK : Rat) * L2.hi))) = q11EdgeS001G023082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082P02LogValue : QI := ⟨((1415614434287 : Rat) / 1099511627776), ((1415614434289 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P02LogValue_exact : logI q11EdgeS001G023082P02LogArgument = q11EdgeS001G023082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P02LogArgument q11EdgeS001G023082P02LogK q11EdgeS001G023082P02LogPositive q11EdgeS001G023082P02LogValue q11EdgeS001G023082P02LogK_exact q11EdgeS001G023082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02LogArgument = N3.frac (355559818753242230532668393872781371785161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (355559818753242230532668393872781371785161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355559818753242230532668393872781371785160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P02LogPositive.lo = N3.frac (1415614434287) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P02LogPositive.hi = N3.frac (1415614434289) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082P02LogValue.lo = N3.frac (1415614434287) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P02LogValue.hi = N3.frac (1415614434289) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1415614434287 : Int) * 1099511627776 = (1415614434287 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P02LogPositive.lo = q11EdgeS001G023082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1415614434289 : Int) * 1099511627776 = (1415614434289 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082P02LogPositive.hi = q11EdgeS001G023082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P02AtanMagnitude : Rat := ((595267262044155435869 : Rat) / 34881305762500000000)
def q11EdgeS001G023082P02AtanReduced : Rat := ((34881305762500000000 : Rat) / 595267262044155435869)
def q11EdgeS001G023082P02AtanRatio : Rat := ((34881305762500000000 : Rat) / 595267262044155435869)
def q11EdgeS001G023082P02AtanDown : Rat := ((16107219279 : Rat) / 274877906944)
def q11EdgeS001G023082P02AtanUp : Rat := ((64428877117 : Rat) / 1099511627776)
def q11EdgeS001G023082P02AtanIndex : Nat := 0
theorem q11EdgeS001G023082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P02AtanArgument = q11EdgeS001G023082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P02AtanArgument = N3.frac (595267262044155435869) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (595267262044155435869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595267262044155435869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P02AtanMagnitude = N3.frac (595267262044155435869) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595267262044155435869 : Int) * 34881305762500000000 = (595267262044155435869 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082P02AtanArgument = q11EdgeS001G023082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P02AtanMagnitude = q11EdgeS001G023082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P02AtanMagnitude = N3.frac (595267262044155435869) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (595267262044155435869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560385956281655435868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (595267262044155435869 : Int) = (34881305762500000000 : Int) * 1 * (595267262044155435869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P02AtanMagnitude) = N3.frac (34881305762500000000) (595267262044155435869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P02AtanReduced = N3.frac (34881305762500000000) (595267262044155435869) := rfl
  have hInt14 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 595267262044155435869 = (34881305762500000000 : Int) * 595267262044155435869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P02AtanMagnitude) = q11EdgeS001G023082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P02AtanIndex_exact : atIdx q11EdgeS001G023082P02AtanReduced = q11EdgeS001G023082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P02AtanReduced = N3.frac (34881305762500000000) (595267262044155435869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595267262044155435869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595267262044155435868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 595267262044155435869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316216815944155435868 rfl
  have hBridge13 : q11EdgeS001G023082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P02AtanIndex]
theorem q11EdgeS001G023082P02AtanRatio_exact : (q11EdgeS001G023082P02AtanReduced - (q11EdgeS001G023082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P02AtanReduced * ((q11EdgeS001G023082P02AtanIndex : Rat) / 4)) = q11EdgeS001G023082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P02AtanReduced = N3.frac (34881305762500000000) (595267262044155435869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 595267262044155435869) * (595267262044155435869 : Int) = (34881305762500000000 : Int) * 595267262044155435869 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P02AtanReduced - ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (595267262044155435869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595267262044155435869 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P02AtanReduced * ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P02AtanReduced * ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (595267262044155435869 : Int) = (34881305762500000000 : Int) * 595267262044155435869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P02AtanReduced - ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P02AtanReduced * ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (595267262044155435869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P02AtanRatio = N3.frac (34881305762500000000) (595267262044155435869) := rfl
  have hInt35 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595267262044155435869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 595267262044155435869 = (34881305762500000000 : Int) * 595267262044155435869 := rfl
  have hBridge38 : ((q11EdgeS001G023082P02AtanReduced - ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P02AtanReduced * ((q11EdgeS001G023082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P02AtanDown_exact : rdn q11EdgeS001G023082P02AtanRatio = q11EdgeS001G023082P02AtanDown := by
  have hBridge1 : q11EdgeS001G023082P02AtanRatio = N3.frac (34881305762500000000) (595267262044155435869) := rfl
  have hInt2 : 0 < (595267262044155435869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64428877116 : Int) * 595267262044155435869 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458082315592780326196 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((64428877116 : Int)+1) * 595267262044155435869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137184946451375109672 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P02AtanRatio) = N3.frac (64428877116) 1099511627776 := root129_rdn_cert (64428877116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64428877116 : Int) * 274877906944 = (16107219279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P02AtanRatio) = q11EdgeS001G023082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P02AtanUp_exact : rup q11EdgeS001G023082P02AtanRatio = q11EdgeS001G023082P02AtanUp := by
  have hBridge1 : q11EdgeS001G023082P02AtanRatio = N3.frac (34881305762500000000) (595267262044155435869) := rfl
  have hInt2 : 0 < (595267262044155435869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64428877117 : Int)-1) * 595267262044155435869 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458082315592780326195 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (64428877117 : Int) * 595267262044155435869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137184946451375109673 rfl
  have hBridge5 : (rup q11EdgeS001G023082P02AtanRatio) = N3.frac (64428877117) 1099511627776 := root129_rup_cert (64428877117 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P02AtanUp = N3.frac (64428877117) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64428877117 : Int) * 1099511627776 = (64428877117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P02AtanRatio) = q11EdgeS001G023082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P02AtanH0 : Rat := ((947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G023082P02AtanH1 : Rat := ((12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G023082P02AtanH2 : Rat := ((33133407723137219678798217894210068273569378899359056169073855094144637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G023082P02AtanH3 : Rat := ((62631655763466990714777784781734039391552673095 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G023082P02AtanH4 : Rat := ((828801518368941454091927 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G023082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P02AtanP1 : Rat := ((259442512901789279841 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G023082P02AtanP2 : Rat := ((67310417500795096926463906420149408985281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G023082P02AtanP3 : Rat := ((17463183860874854867724328661196168787762825566330327559020321 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G023082P02AtanP4 : Rat := ((4530692304131342862147136858764846612968471057891483244667389405852922698074648961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G023082P02AtanP5 : Rat := ((1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G023082P02AtanP6 : Rat := ((304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G023082P02AtanH6_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 6 0 = q11EdgeS001G023082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P02AtanH5_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 5 1 = q11EdgeS001G023082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-259442512901789279841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH6)) = q11EdgeS001G023082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P02AtanDown ^ 2) 5 0 q11EdgeS001G023082P02AtanH6 q11EdgeS001G023082P02AtanH5 q11EdgeS001G023082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc454cf92b691155 : q11EdgeS001G023082P02AtanH4 = N3.frac (828801518368941454091927) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanH4_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 4 2 = q11EdgeS001G023082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH4 = N3.frac (828801518368941454091927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fc454cf92b691155
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-259442512901789279841 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-259442512901789279841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH5) = N3.frac (-259442512901789279841) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-259442512901789279841 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828801518368941454091927 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH5)) = N3.frac (828801518368941454091927) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828801518368941454091927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828801518368941454091927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH5)) = q11EdgeS001G023082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P02AtanDown ^ 2) 4 1 q11EdgeS001G023082P02AtanH5 q11EdgeS001G023082P02AtanH4 q11EdgeS001G023082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4ccad6a3bf3197c : q11EdgeS001G023082P02AtanH3 = N3.frac (62631655763466990714777784781734039391552673095) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanH3_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 3 3 = q11EdgeS001G023082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH3 = N3.frac (62631655763466990714777784781734039391552673095) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e4ccad6a3bf3197c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P02AtanH4 = N3.frac (828801518368941454091927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fc454cf92b691155
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-259442512901789279841 : Int) * (828801518368941454091927 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-23891816513606293112399696291963801326882623 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH4) = N3.frac (-23891816513606293112399696291963801326882623) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-23891816513606293112399696291963801326882623 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62631655763466990714777784781734039391552673095 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH4)) = N3.frac (62631655763466990714777784781734039391552673095) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62631655763466990714777784781734039391552673095 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62631655763466990714777784781734039391552673095 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH4)) = q11EdgeS001G023082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P02AtanDown ^ 2) 3 2 q11EdgeS001G023082P02AtanH4 q11EdgeS001G023082P02AtanH3 q11EdgeS001G023082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46e1a808e63dcd76 : q11EdgeS001G023082P02AtanH2 = N3.frac (33133407723137219678798217894210068273569378899359056169073855094144637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanH2_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 2 4 = q11EdgeS001G023082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH2 = N3.frac (33133407723137219678798217894210068273569378899359056169073855094144637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_46e1a808e63dcd76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P02AtanH3 = N3.frac (62631655763466990714777784781734039391552673095) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e4ccad6a3bf3197c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-259442512901789279841 : Int) * (62631655763466990714777784781734039391552673095 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-16249314158473709646308938599623343270316605842185825529158546577895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH3) = N3.frac (-16249314158473709646308938599623343270316605842185825529158546577895) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-16249314158473709646308938599623343270316605842185825529158546577895 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33133407723137219678798217894210068273569378899359056169073855094144637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH3)) = N3.frac (33133407723137219678798217894210068273569378899359056169073855094144637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33133407723137219678798217894210068273569378899359056169073855094144637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33133407723137219678798217894210068273569378899359056169073855094144637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH3)) = q11EdgeS001G023082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P02AtanDown ^ 2) 2 3 q11EdgeS001G023082P02AtanH3 q11EdgeS001G023082P02AtanH2 q11EdgeS001G023082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7b2c49572f77a048 : q11EdgeS001G023082P02AtanH1 = N3.frac (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanH1_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 1 5 = q11EdgeS001G023082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH1 = N3.frac (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7b2c49572f77a048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P02AtanH2 = N3.frac (33133407723137219678798217894210068273569378899359056169073855094144637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_46e1a808e63dcd76
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-259442512901789279841 : Int) * (33133407723137219678798217894210068273569378899359056169073855094144637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-8596214560690272683489383638963668619760239859923081094656282158339461235898425456122362717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH2) = N3.frac (-8596214560690272683489383638963668619760239859923081094656282158339461235898425456122362717) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-8596214560690272683489383638963668619760239859923081094656282158339461235898425456122362717 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH2)) = N3.frac (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH2)) = q11EdgeS001G023082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P02AtanDown ^ 2) 1 4 q11EdgeS001G023082P02AtanH2 q11EdgeS001G023082P02AtanH1 q11EdgeS001G023082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c712b34811a015c7 : q11EdgeS001G023082P02AtanH0 = N3.frac (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanH0_exact : hsum (-q11EdgeS001G023082P02AtanDown ^ 2) 0 6 = q11EdgeS001G023082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge8 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (-259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P02AtanH0 = N3.frac (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c712b34811a015c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P02AtanH1 = N3.frac (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7b2c49572f77a048
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-259442512901789279841 : Int) * (12522352970538363473363157289684878466217764585402398060634656321547970422834458833721360748009 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1082943574039886226371660167397939185405726650979854418741962012871075650205718845974771678047400211204533728195523 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH1) = N3.frac (-1082943574039886226371660167397939185405726650979854418741962012871075650205718845974771678047400211204533728195523) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1082943574039886226371660167397939185405726650979854418741962012871075650205718845974771678047400211204533728195523 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH1)) = N3.frac (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P02AtanDown ^ 2)) * q11EdgeS001G023082P02AtanH1)) = q11EdgeS001G023082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P02AtanDown ^ 2) 0 5 q11EdgeS001G023082P02AtanH1 q11EdgeS001G023082P02AtanH0 q11EdgeS001G023082P02AtanH1_exact hBridge33
theorem q11EdgeS001G023082P02AtanP0_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3170477b80610e1 : q11EdgeS001G023082P02AtanP1 = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanP1_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP1 = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f3170477b80610e1
  have hBridge2 : q11EdgeS001G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge10 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (259442512901789279841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02AtanP0 * (q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259442512901789279841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (259442512901789279841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P02AtanP0 * (q11EdgeS001G023082P02AtanDown ^ 2)) = q11EdgeS001G023082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02AtanDown ^ 2) 0 q11EdgeS001G023082P02AtanP0 q11EdgeS001G023082P02AtanP1 q11EdgeS001G023082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ec9eaf2dcd85032 : q11EdgeS001G023082P02AtanP2 = N3.frac (67310417500795096926463906420149408985281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanP2_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP2 = N3.frac (67310417500795096926463906420149408985281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ec9eaf2dcd85032
  have hBridge2 : q11EdgeS001G023082P02AtanP1 = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f3170477b80610e1
  have hBridge3 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge10 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259442512901789279841 : Int) * (259442512901789279841 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (67310417500795096926463906420149408985281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02AtanP1 * (q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (67310417500795096926463906420149408985281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67310417500795096926463906420149408985281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (67310417500795096926463906420149408985281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P02AtanP1 * (q11EdgeS001G023082P02AtanDown ^ 2)) = q11EdgeS001G023082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02AtanDown ^ 2) 1 q11EdgeS001G023082P02AtanP1 q11EdgeS001G023082P02AtanP2 q11EdgeS001G023082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c2d74e77be570d6 : q11EdgeS001G023082P02AtanP3 = N3.frac (17463183860874854867724328661196168787762825566330327559020321) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanP3_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP3 = N3.frac (17463183860874854867724328661196168787762825566330327559020321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8c2d74e77be570d6
  have hBridge2 : q11EdgeS001G023082P02AtanP2 = N3.frac (67310417500795096926463906420149408985281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ec9eaf2dcd85032
  have hBridge3 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge10 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67310417500795096926463906420149408985281 : Int) * (259442512901789279841 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17463183860874854867724328661196168787762825566330327559020321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02AtanP2 * (q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (17463183860874854867724328661196168787762825566330327559020321) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17463183860874854867724328661196168787762825566330327559020321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17463183860874854867724328661196168787762825566330327559020321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P02AtanP2 * (q11EdgeS001G023082P02AtanDown ^ 2)) = q11EdgeS001G023082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02AtanDown ^ 2) 2 q11EdgeS001G023082P02AtanP2 q11EdgeS001G023082P02AtanP3 q11EdgeS001G023082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4eca8a4ccf10d4eb : q11EdgeS001G023082P02AtanP4 = N3.frac (4530692304131342862147136858764846612968471057891483244667389405852922698074648961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanP4_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP4 = N3.frac (4530692304131342862147136858764846612968471057891483244667389405852922698074648961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4eca8a4ccf10d4eb
  have hBridge2 : q11EdgeS001G023082P02AtanP3 = N3.frac (17463183860874854867724328661196168787762825566330327559020321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8c2d74e77be570d6
  have hBridge3 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge10 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17463183860874854867724328661196168787762825566330327559020321 : Int) * (259442512901789279841 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4530692304131342862147136858764846612968471057891483244667389405852922698074648961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02AtanP3 * (q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (4530692304131342862147136858764846612968471057891483244667389405852922698074648961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4530692304131342862147136858764846612968471057891483244667389405852922698074648961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4530692304131342862147136858764846612968471057891483244667389405852922698074648961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P02AtanP3 * (q11EdgeS001G023082P02AtanDown ^ 2)) = q11EdgeS001G023082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02AtanDown ^ 2) 3 q11EdgeS001G023082P02AtanP3 q11EdgeS001G023082P02AtanP4 q11EdgeS001G023082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6863b631154aea6d : q11EdgeS001G023082P02AtanP5 = N3.frac (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanP5_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP5 = N3.frac (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6863b631154aea6d
  have hBridge2 : q11EdgeS001G023082P02AtanP4 = N3.frac (4530692304131342862147136858764846612968471057891483244667389405852922698074648961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4eca8a4ccf10d4eb
  have hBridge3 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge10 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4530692304131342862147136858764846612968471057891483244667389405852922698074648961 : Int) * (259442512901789279841 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02AtanP4 * (q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P02AtanP4 * (q11EdgeS001G023082P02AtanDown ^ 2)) = q11EdgeS001G023082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02AtanDown ^ 2) 4 q11EdgeS001G023082P02AtanP4 q11EdgeS001G023082P02AtanP5 q11EdgeS001G023082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a03550a879d49b6a : q11EdgeS001G023082P02AtanP6 = N3.frac (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanP6_exact : (q11EdgeS001G023082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P02AtanP6 = N3.frac (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a03550a879d49b6a
  have hBridge2 : q11EdgeS001G023082P02AtanP5 = N3.frac (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6863b631154aea6d
  have hBridge3 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16107219279 : Int) * (16107219279 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259442512901789279841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P02AtanDown ^ 2) = (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanDown) := pow_two q11EdgeS001G023082P02AtanDown
  have hBridge10 : (q11EdgeS001G023082P02AtanDown ^ 2) = N3.frac (259442512901789279841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1175454196568633320212487528977663309408849863934329402937230207072592863211924520221810395799068895201 : Int) * (259442512901789279841 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P02AtanP5 * (q11EdgeS001G023082P02AtanDown ^ 2)) = N3.frac (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P02AtanP5 * (q11EdgeS001G023082P02AtanDown ^ 2)) = q11EdgeS001G023082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P02AtanDown ^ 2) 5 q11EdgeS001G023082P02AtanP5 q11EdgeS001G023082P02AtanP6 q11EdgeS001G023082P02AtanP5_exact hBridge19
def q11EdgeS001G023082P02AtanSeries : QI := ⟨((14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Rat) / (5005 * 2 ^ 494)), ((14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G023082P02AtanShifted : QI := ⟨((14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Rat) / (5005 * 2 ^ 494)), ((14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G023082P02AtanPositive : QI := ⟨((7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G023082P02AtanValue : QI := ⟨((1662753540503 : Rat) / 1099511627776), ((1662753540505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_84169e7205d4ca22 : q11EdgeS001G023082P02AtanSeries.lo = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c76285db98720b1b : q11EdgeS001G023082P02AtanSeries.hi = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanSeries_exact : atser q11EdgeS001G023082P02AtanRatio = q11EdgeS001G023082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P02AtanRatio q11EdgeS001G023082P02AtanDown q11EdgeS001G023082P02AtanUp q11EdgeS001G023082P02AtanH0 q11EdgeS001G023082P02AtanP6 q11EdgeS001G023082P02AtanSeries
    q11EdgeS001G023082P02AtanDown_exact q11EdgeS001G023082P02AtanUp_exact q11EdgeS001G023082P02AtanH0_exact q11EdgeS001G023082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02AtanDown = N3.frac (16107219279) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G023082P02AtanUp = N3.frac (64428877117) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P02AtanH0 = N3.frac (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c712b34811a015c7
  have hBridge7 : q11EdgeS001G023082P02AtanP6 = N3.frac (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a03550a879d49b6a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16107219279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16107219279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16107219279 : Int) * (947027830526702269819092742242307767999325499544594956028763848026791604476445911491181010080120882395704952288562237 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (15253984929609243524723150460134277370170194945261005595992662331475363840138352286971478404041216411574590514298104834997767123 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanH0) = N3.frac (15253984929609243524723150460134277370170194945261005595992662331475363840138352286971478404041216411574590514298104834997767123) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16107219279 : Int) * (304962790558720002412537233450653638735225858496756101562924934437229997348198908805218921528300519840901695653653290943041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) = N3.frac (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) / (13 : Rat)) = N3.frac (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15253984929609243524723150460134277370170194945261005595992662331475363840138352286971478404041216411574590514298104834997767123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanH0) - ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) / (13 : Rat))) = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15253984929609243524723150460134277370170194945261005595992662331475363840138352286971478404041216411574590514298104834997767123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4912102539465054004422146237941691984987531124398275838055226535597162028644028339834185068656230277287093804976314794659546086087439 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (14983260689651360091329055232410669182097832887958673698815349909330431127503245083842454708055175795589719671525729205120856629149848725360992191918479 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanH0) + ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) / (13 : Rat))) = N3.frac (14983260689651360091329055232410669182097832887958673698815349909330431127503245083842454708055175795589719671525729205120856629149848725360992191918479) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64428877117 : Int) * 274877906944 - (16107219279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G023082P02AtanUp - q11EdgeS001G023082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((14983260689651360091329055232410669182097832887958673698815349909330431127503245083842454708055175795589719671525729205120856629149848725360992191918479 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanH0) + ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P02AtanUp - q11EdgeS001G023082P02AtanDown)) = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P02AtanSeries.lo = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84169e7205d4ca22
  have hBridge52 : q11EdgeS001G023082P02AtanSeries.hi = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c76285db98720b1b
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanH0) - ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) / (13 : Rat))) = q11EdgeS001G023082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanH0) + ((q11EdgeS001G023082P02AtanDown * q11EdgeS001G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P02AtanUp - q11EdgeS001G023082P02AtanDown)) = q11EdgeS001G023082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a432b0aaebac1e91 : q11EdgeS001G023082P02AtanShifted.lo = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fddb66fe87dbfc5f : q11EdgeS001G023082P02AtanShifted.hi = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanShifted_exact : atanS q11EdgeS001G023082P02AtanReduced = q11EdgeS001G023082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P02AtanReduced q11EdgeS001G023082P02AtanRatio q11EdgeS001G023082P02AtanIndex q11EdgeS001G023082P02AtanSeries q11EdgeS001G023082P02AtanShifted
    q11EdgeS001G023082P02AtanIndex_exact q11EdgeS001G023082P02AtanRatio_exact q11EdgeS001G023082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02AtanSeries.lo = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84169e7205d4ca22
  have hBridge5 : q11EdgeS001G023082P02AtanSeries.hi = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c76285db98720b1b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P02AtanSeries.lo) = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P02AtanSeries.hi) = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P02AtanShifted.lo = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a432b0aaebac1e91
  have hBridge17 : q11EdgeS001G023082P02AtanShifted.hi = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fddb66fe87dbfc5f
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P02AtanSeries.lo) = q11EdgeS001G023082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P02AtanSeries.hi) = q11EdgeS001G023082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_211c5a97fd3d37c2 : q11EdgeS001G023082P02AtanPositive.lo = N3.frac (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9afbbda62eff373 : q11EdgeS001G023082P02AtanPositive.hi = N3.frac (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P02AtanPositive_exact : atanP q11EdgeS001G023082P02AtanMagnitude = q11EdgeS001G023082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P02AtanMagnitude q11EdgeS001G023082P02AtanReduced q11EdgeS001G023082P02AtanShifted q11EdgeS001G023082P02AtanPositive
    q11EdgeS001G023082P02AtanReduced_exact q11EdgeS001G023082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02AtanMagnitude = N3.frac (595267262044155435869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (595267262044155435869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560385956281655435868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P02AtanShifted.lo = N3.frac (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a432b0aaebac1e91
  have hBridge24 : q11EdgeS001G023082P02AtanShifted.hi = N3.frac (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fddb66fe87dbfc5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (14983260689884181071495424031591428584240518500402832099470711630399798068104787460610938330855021312954352416846152656041775811265518528954670038528399 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P02AtanShifted.hi) = N3.frac (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (14983260689651356309010099844319085777045229672855845258416384122658035824978812674027692652153354123267216806228415694058626797387456837510505904590449 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P02AtanShifted.lo) = N3.frac (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P02AtanPositive.lo = N3.frac (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_211c5a97fd3d37c2
  have hBridge46 : q11EdgeS001G023082P02AtanPositive.hi = N3.frac (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9afbbda62eff373
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P02AtanShifted.hi) = q11EdgeS001G023082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P02AtanShifted.lo) = q11EdgeS001G023082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P02AtanValue_exact : atanI q11EdgeS001G023082P02AtanArgument = q11EdgeS001G023082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P02AtanArgument q11EdgeS001G023082P02AtanMagnitude q11EdgeS001G023082P02AtanPositive q11EdgeS001G023082P02AtanValue
    q11EdgeS001G023082P02AtanMagnitude_exact q11EdgeS001G023082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02AtanArgument = N3.frac (595267262044155435869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (595267262044155435869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595267262044155435869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P02AtanPositive.lo = N3.frac (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_211c5a97fd3d37c2
  have hBridge10 : q11EdgeS001G023082P02AtanPositive.hi = N3.frac (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9afbbda62eff373
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662753540503 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 975992174568632994242647905130940073832200124008300696195586213386808660731019336678985952573285139936214259648101778132036243236842654127076053805709442032894738432 rfl
  have hInt13 : (7383802587033367190180497766748313165531283931039678861352559373366034291009726092178760601362466190874744165866744088272989766045026722265387501239571028862888587757 : Int) * 1099511627776 < ((1662753540503 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3906617667409973605152631512092434101252716658503630744445063968777249324516770328540430311749457771205952549808973267990375356224044179609793424594290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P02AtanPositive.lo) = N3.frac (1662753540503) 1099511627776 := root129_rdn_cert (1662753540503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662753540505 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 976071522388683770458130509206907497833572765617710043537429290386563442140469675472398237675452774506271165395319719623018040940288111942120792438469607343075098623 rfl
  have hInt17 : (7383802587037807970129023597240103606197237852454923746621872955457872555450286955443539892423609374843982719253668032358713665695149883053635136132359433673662778899 : Int) * 1099511627776 ≤ (1662753540505 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3906538319589922828937148908016466677251344016894221397103220891777494543107319989747018026647290136635895644061755326499393558520598721794748685961530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G023082P02AtanPositive.hi) = N3.frac (1662753540505) 1099511627776 := root129_rup_cert (1662753540505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P02AtanValue.lo = N3.frac (1662753540503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082P02AtanValue.hi = N3.frac (1662753540505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662753540503 : Int) * 1099511627776 = (1662753540503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P02AtanPositive.lo) = q11EdgeS001G023082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662753540505 : Int) * 1099511627776 = (1662753540505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P02AtanPositive.hi) = q11EdgeS001G023082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P02 : EV := ⟨⟨((-559214755227 : Rat) / 1099511627776), ((-69901844403 : Rat) / 137438953472)⟩, ⟨((1415614434287 : Rat) / 2199023255552), ((1415614434289 : Rat) / 2199023255552)⟩, ⟨((1662753540503 : Rat) / 1099511627776), ((1662753540505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082P02AtU_exact : edge q11EdgeS001G023082P02U q11EdgeS001G023082Y = q11EdgeS001G023082P02 := by
  refine q11Edge082_exact q11EdgeS001G023082P02U q11EdgeS001G023082Y q11EdgeS001G023082P02LogArgument q11EdgeS001G023082P02AtanArgument q11EdgeS001G023082P02LogValue q11EdgeS001G023082P02AtanValue q11EdgeS001G023082P02
    q11EdgeS001G023082P02LogArgument_exact q11EdgeS001G023082P02AtanArgument_exact q11EdgeS001G023082P02LogValue_exact q11EdgeS001G023082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P02U = N3.frac (595267262044155435869) (313242445333504405000) := rfl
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
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (595267262044155435869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595267262044155435869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P02LogValue.lo = N3.frac (1415614434287) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P02LogValue.hi = N3.frac (1415614434289) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1415614434287 : Int) * (2199023255552 : Int) = (1415614434287 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) = N3.frac (1415614434287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1415614434289 : Int) * (2199023255552 : Int) = (1415614434289 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) = N3.frac (1415614434289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P02AtanValue.lo = N3.frac (1662753540503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082P02AtanValue.hi = N3.frac (1662753540505) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1415614434287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783408821265 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) - (1 : Rat)) = N3.frac (-783408821265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595267262044155435869 : Int) * (-783408821265 : Int) * (137765484382870449412806541312000 : Int) = (-93267524819131136879315118190857 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) - (1 : Rat))) = N3.frac (-93267524819131136879315118190857) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1662753540503 : Int) * (2152585693482350772075102208 : Int) = (362493841587278569053359375 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.lo) = N3.frac (362493841587278569053359375) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-93267524819131136879315118190857 : Int) * 2152585693482350772075102208 + (362493841587278569053359375 : Int) * 137765484382870449412806541312000) * (137765484382870449412806541312000 : Int) = (-70067918957545308459900118190857 : Int) * 137765484382870449412806541312000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.lo)) = N3.frac (-70067918957545308459900118190857) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1415614434289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783408821263 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) - (1 : Rat)) = N3.frac (-783408821263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595267262044155435869 : Int) * (-783408821263 : Int) * (688827421914352247064032706560000 : Int) = (-466337624094465149872487280082547 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) - (1 : Rat))) = N3.frac (-466337624094465149872487280082547) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1662753540505 : Int) * (2152585693482350772075102208 : Int) = (362493841587714585375390625 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.hi) = N3.frac (362493841587714585375390625) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-466337624094465149872487280082547 : Int) * 2152585693482350772075102208 + (362493841587714585375390625 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (-350339594786396482552362280082547 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.hi)) = N3.frac (-350339594786396482552362280082547) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137765484382870449412806541312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-559214755227 : Int) * 137765484382870449412806541312000 ≤ (-70067918957545308459900118190857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8498378017293304490575127379968 rfl
  have hInt80 : (-70067918957545308459900118190857 : Int) * 1099511627776 < ((-559214755227 : Int)+1) * 137765484382870449412806541312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129267106365577144922231413932031 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.lo))) = N3.frac (-559214755227) 1099511627776 := root129_rdn_cert (-559214755227 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-559214755224 : Int)-1) * 688827421914352247064032706560000 < (-350339594786396482552362280082547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127253203873141172720576157974527 rfl
  have hInt84 : (-350339594786396482552362280082547 : Int) * 1099511627776 ≤ (-559214755224 : Int) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561574218041211074343456548585472 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.hi))) = N3.frac (-559214755224) 1099511627776 := root129_rup_cert (-559214755224 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P02.g.lo = N3.frac (-559214755227) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-559214755227 : Int) * 1099511627776 = (-559214755227 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.lo))) = q11EdgeS001G023082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P02.g.hi = N3.frac (-69901844403) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-559214755224 : Int) * 137438953472 = (-69901844403 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P02AtanValue.hi))) = q11EdgeS001G023082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P02.l.lo = N3.frac (1415614434287) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415614434287 : Int) * 2199023255552 = (1415614434287 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.lo) = q11EdgeS001G023082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P02.l.hi = N3.frac (1415614434289) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1415614434289 : Int) * 2199023255552 = (1415614434289 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P02LogValue.hi) = q11EdgeS001G023082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P02.a.lo = N3.frac (1662753540503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1662753540503 : Int) * 1099511627776 = (1662753540503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082P02AtanValue.lo = q11EdgeS001G023082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P02.a.hi = N3.frac (1662753540505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1662753540505 : Int) * 1099511627776 = (1662753540505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082P02AtanValue.hi = q11EdgeS001G023082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P02_exact : edge (q11EdgeS001G023082X - pinnedEdge 2) q11EdgeS001G023082Y = q11EdgeS001G023082P02 := by
  rw [q11EdgeS001G023082P02U_exact]
  exact q11EdgeS001G023082P02AtU_exact

end Li2Lean.P0.Q11Data
end
