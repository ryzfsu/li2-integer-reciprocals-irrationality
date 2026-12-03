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
def q11EdgeS001G023082P06U : Rat := ((438646039377403233369 : Rat) / 313242445333504405000)
def q11EdgeS001G023082P06LogArgument : Rat := ((193627053353179403695048401339375875090161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082P06AtanArgument : Rat := ((438646039377403233369 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082P06U_exact : q11EdgeS001G023082X - pinnedEdge 6 = q11EdgeS001G023082P06U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (32 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (438646039377403233369 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 6) = N3.frac (438646039377403233369) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P06U = N3.frac (438646039377403233369) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (438646039377403233369 : Int) * 313242445333504405000 = (438646039377403233369 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 6) = q11EdgeS001G023082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P06LogArgument_exact : q11EdgeS001G023082P06U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P06LogArgument := by
  have hBridge1 : q11EdgeS001G023082P06U = N3.frac (438646039377403233369) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (438646039377403233369 : Int) * (438646039377403233369 : Int) * (98120829558513495592165638154404025000000 : Int) = (192410347861482387988642151339375875090161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082P06U * q11EdgeS001G023082P06U) = N3.frac (192410347861482387988642151339375875090161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06U ^ 2) = (q11EdgeS001G023082P06U * q11EdgeS001G023082P06U) := pow_two q11EdgeS001G023082P06U
  have hBridge8 : (q11EdgeS001G023082P06U ^ 2) = N3.frac (192410347861482387988642151339375875090161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((192410347861482387988642151339375875090161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (193627053353179403695048401339375875090161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P06U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (193627053353179403695048401339375875090161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P06LogArgument = N3.frac (193627053353179403695048401339375875090161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193627053353179403695048401339375875090161 : Int) * 98120829558513495592165638154404025000000 = (193627053353179403695048401339375875090161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P06U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P06AtanArgument_exact : q11EdgeS001G023082P06U / q11EdgeS001G023082Y = q11EdgeS001G023082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P06U = N3.frac (438646039377403233369) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (438646039377403233369 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (438646039377403233369 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P06U / q11EdgeS001G023082Y) = N3.frac (438646039377403233369) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P06AtanArgument = N3.frac (438646039377403233369) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (438646039377403233369 : Int) * 34881305762500000000 = (438646039377403233369 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P06U / q11EdgeS001G023082Y) = q11EdgeS001G023082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P06LogK : Int := 1
def q11EdgeS001G023082P06LogDown : Rat := ((271215599139 : Rat) / 274877906944)
def q11EdgeS001G023082P06LogUp : Rat := ((1084862396557 : Rat) / 1099511627776)
def q11EdgeS001G023082P06LogY : Rat := ((-3662307805 : Rat) / 546093506083)
theorem q11EdgeS001G023082P06LogK_exact : logRed q11EdgeS001G023082P06LogArgument = q11EdgeS001G023082P06LogK := by
  have hBridge1 : q11EdgeS001G023082P06LogArgument = N3.frac (193627053353179403695048401339375875090161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21757051178471449579468665748378951399441 : Int) * 193627053353179403695048401339375875090161 + (-42934346644812124065176986014808254705720 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P06LogArgument.num = (193627053353179403695048401339375875090161 : Int) ∧ q11EdgeS001G023082P06LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (21757051178471449579468665748378951399441) (-42934346644812124065176986014808254705720) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193627053353179403695048401339375875090161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193627053353179403695048401339375875090161 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193627053353179403695048401339375875090161 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196241659117026991184331276308808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193627053353179403695048401339375875090161 : Int) * 1 * (196241659117026991184331276308808050000000 : Int) = (193627053353179403695048401339375875090161 : Int) * 98120829558513495592165638154404025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P06LogArgument / pow2z (1 : Int)) = N3.frac (193627053353179403695048401339375875090161) (196241659117026991184331276308808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196241659117026991184331276308808050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196241659117026991184331276308808049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193627053353179403695048401339375875090161 : Int) * 3 ≤ (4 : Int) * 196241659117026991184331276308808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204085476408569753652179901217104574729517 rfl
  have hBridge42 : (q11EdgeS001G023082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196241659117026991184331276308808050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196241659117026991184331276308808049999999 rfl
  have hInt45 : (2 : Int) * 196241659117026991184331276308808050000000 ≤ (193627053353179403695048401339375875090161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188397841825484228716482651400511525270483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193627053353179403695048401339375875090161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G023082P06LogDown_exact : rdn (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK) = q11EdgeS001G023082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogArgument = N3.frac (193627053353179403695048401339375875090161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196241659117026991184331276308808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193627053353179403695048401339375875090161 : Int) * 1 * (196241659117026991184331276308808050000000 : Int) = (193627053353179403695048401339375875090161 : Int) * 98120829558513495592165638154404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK) = N3.frac (193627053353179403695048401339375875090161) (196241659117026991184331276308808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196241659117026991184331276308808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084862396556 : Int) * 196241659117026991184331276308808050000000 ≤ (193627053353179403695048401339375875090161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176659728183695163980369502296071911936 rfl
  have hInt18 : (193627053353179403695048401339375875090161 : Int) * 1099511627776 < ((1084862396556 : Int)+1) * 196241659117026991184331276308808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195064999388843296020350906806511978088063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK)) = N3.frac (1084862396556) 1099511627776 := root129_rdn_cert (1084862396556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P06LogDown = N3.frac (271215599139) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084862396556 : Int) * 274877906944 = (271215599139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK)) = q11EdgeS001G023082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P06LogUp_exact : rup (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK) = q11EdgeS001G023082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogArgument = N3.frac (193627053353179403695048401339375875090161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196241659117026991184331276308808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193627053353179403695048401339375875090161 : Int) * 1 * (196241659117026991184331276308808050000000 : Int) = (193627053353179403695048401339375875090161 : Int) * 98120829558513495592165638154404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK) = N3.frac (193627053353179403695048401339375875090161) (196241659117026991184331276308808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196241659117026991184331276308808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084862396557 : Int)-1) * 196241659117026991184331276308808050000000 < (193627053353179403695048401339375875090161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176659728183695163980369502296071911935 rfl
  have hInt18 : (193627053353179403695048401339375875090161 : Int) * 1099511627776 ≤ (1084862396557 : Int) * 196241659117026991184331276308808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195064999388843296020350906806511978088064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK)) = N3.frac (1084862396557) 1099511627776 := root129_rup_cert (1084862396557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P06LogUp = N3.frac (1084862396557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084862396557 : Int) * 1099511627776 = (1084862396557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P06LogArgument / pow2z q11EdgeS001G023082P06LogK)) = q11EdgeS001G023082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P06LogY_exact : logCoordinate q11EdgeS001G023082P06LogDown = q11EdgeS001G023082P06LogY := by
  have hBridge1 : q11EdgeS001G023082P06LogDown = N3.frac (271215599139) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271215599139 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3662307805 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P06LogDown - (1 : Rat)) = N3.frac (-3662307805) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271215599139 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546093506083 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P06LogDown + (1 : Rat)) = N3.frac (546093506083) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3662307805 : Int) * 274877906944 * (546093506083 : Int) = (-3662307805 : Int) * 274877906944 * (546093506083 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P06LogDown - (1 : Rat)) / (q11EdgeS001G023082P06LogDown + (1 : Rat))) = N3.frac (-3662307805) (546093506083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P06LogDown = ((q11EdgeS001G023082P06LogDown - (1 : Rat)) / (q11EdgeS001G023082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P06LogDown = N3.frac (-3662307805) (546093506083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt23 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3662307805 : Int) * 546093506083 = (-3662307805 : Int) * 546093506083 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P06LogDown = q11EdgeS001G023082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P06LogH0 : Rat := ((1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932 : Rat) / 1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157)
def q11EdgeS001G023082P06LogH1 : Rat := ((1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631 : Rat) / 5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413)
def q11EdgeS001G023082P06LogH2 : Rat := ((18380158807121368950979616784261147937429959087171991587079492618287978592 : Rat) / 91897841683652689268020109264575620006908685750092034173615613626496543585)
def q11EdgeS001G023082P06LogH3 : Rat := ((8804778507975601946735092106043633090403462440479 : Rat) / 61631293557324039539439739483972415025865716000453)
def q11EdgeS001G023082P06LogH4 : Rat := ((3280520003732386213294004 : Rat) / 29523593621216332242286011)
def q11EdgeS001G023082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P06LogP1 : Rat := ((13412498458563918025 : Rat) / 298218117386023558002889)
def q11EdgeS001G023082P06LogP2 : Rat := ((179895114900979477045819814438919900625 : Rat) / 88934045537264126319537863613235808118132346321)
def q11EdgeS001G023082P06LogP3 : Rat := ((2412842951312566156468813073769070846582587929743646265625 : Rat) / 26521743631645797768548372082128606062599909307385868448373914466521369)
def q11EdgeS001G023082P06LogP4 : Rat := ((32362252365236608281400295541655637020535748915225998857722646664659875390625 : Rat) / 7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041)
def q11EdgeS001G023082P06LogP5 : Rat := ((434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625 : Rat) / 2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449)
def q11EdgeS001G023082P06LogP6 : Rat := ((5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625 : Rat) / 703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161)
theorem q11EdgeS001G023082P06LogH6_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 6 0 = q11EdgeS001G023082P06LogH6 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P06LogH5_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 5 1 = q11EdgeS001G023082P06LogH5 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13412498458563918025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298218117386023558002889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH6)) = q11EdgeS001G023082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 5 0 q11EdgeS001G023082P06LogH6 q11EdgeS001G023082P06LogH5 q11EdgeS001G023082P06LogH6_exact hBridge32
theorem q11EdgeS001G023082P06LogH4_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 4 2 = q11EdgeS001G023082P06LogH4 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH4 = N3.frac (3280520003732386213294004) (29523593621216332242286011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3280399291246259138031779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13412498458563918025 : Int) * (1 : Int) * (3280399291246259138031779 : Int) = (13412498458563918025 : Int) * 298218117386023558002889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH5) = N3.frac (13412498458563918025) (3280399291246259138031779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3280399291246259138031779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29523593621216332242286011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3280399291246259138031779 + (13412498458563918025 : Int) * 9) * (29523593621216332242286011 : Int) = (3280520003732386213294004 : Int) * 9 * 3280399291246259138031779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH5)) = N3.frac (3280520003732386213294004) (29523593621216332242286011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29523593621216332242286011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29523593621216332242286011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3280520003732386213294004 : Int) * 29523593621216332242286011 = (3280520003732386213294004 : Int) * 29523593621216332242286011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH5)) = q11EdgeS001G023082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 4 1 q11EdgeS001G023082P06LogH5 q11EdgeS001G023082P06LogH4 q11EdgeS001G023082P06LogH5_exact hBridge32
theorem q11EdgeS001G023082P06LogH3_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 3 3 = q11EdgeS001G023082P06LogH3 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH3 = N3.frac (8804778507975601946735092106043633090403462440479) (61631293557324039539439739483972415025865716000453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P06LogH4 = N3.frac (3280520003732386213294004) (29523593621216332242286011) := rfl
  have hInt19 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29523593621216332242286011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8804470508189148505634248497710345003695102285779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13412498458563918025 : Int) * (3280520003732386213294004 : Int) * (8804470508189148505634248497710345003695102285779 : Int) = (43999969493348728691944047612583815480022100 : Int) * 298218117386023558002889 * 29523593621216332242286011 := rfl
  have hBridge23 : ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH4) = N3.frac (43999969493348728691944047612583815480022100) (8804470508189148505634248497710345003695102285779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8804470508189148505634248497710345003695102285779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61631293557324039539439739483972415025865716000453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8804470508189148505634248497710345003695102285779 + (43999969493348728691944047612583815480022100 : Int) * 7) * (61631293557324039539439739483972415025865716000453 : Int) = (8804778507975601946735092106043633090403462440479 : Int) * 7 * 8804470508189148505634248497710345003695102285779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH4)) = N3.frac (8804778507975601946735092106043633090403462440479) (61631293557324039539439739483972415025865716000453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61631293557324039539439739483972415025865716000453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61631293557324039539439739483972415025865716000453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8804778507975601946735092106043633090403462440479 : Int) * 61631293557324039539439739483972415025865716000453 = (8804778507975601946735092106043633090403462440479 : Int) * 61631293557324039539439739483972415025865716000453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH4)) = q11EdgeS001G023082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 3 2 q11EdgeS001G023082P06LogH4 q11EdgeS001G023082P06LogH3 q11EdgeS001G023082P06LogH4_exact hBridge32
theorem q11EdgeS001G023082P06LogH2_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 2 4 = q11EdgeS001G023082P06LogH2 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH2 = N3.frac (18380158807121368950979616784261147937429959087171991587079492618287978592) (91897841683652689268020109264575620006908685750092034173615613626496543585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P06LogH3 = N3.frac (8804778507975601946735092106043633090403462440479) (61631293557324039539439739483972415025865716000453) := rfl
  have hInt19 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61631293557324039539439739483972415025865716000453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18379568336730537853604021852915124001381737150018406834723122725299308717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13412498458563918025 : Int) * (8804778507975601946735092106043633090403462440479 : Int) * (18379568336730537853604021852915124001381737150018406834723122725299308717 : Int) = (118094078166219475118986269204787209644387430716950471273978597733975 : Int) * 298218117386023558002889 * 61631293557324039539439739483972415025865716000453 := rfl
  have hBridge23 : ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH3) = N3.frac (118094078166219475118986269204787209644387430716950471273978597733975) (18379568336730537853604021852915124001381737150018406834723122725299308717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18379568336730537853604021852915124001381737150018406834723122725299308717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91897841683652689268020109264575620006908685750092034173615613626496543585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18379568336730537853604021852915124001381737150018406834723122725299308717 + (118094078166219475118986269204787209644387430716950471273978597733975 : Int) * 5) * (91897841683652689268020109264575620006908685750092034173615613626496543585 : Int) = (18380158807121368950979616784261147937429959087171991587079492618287978592 : Int) * 5 * 18379568336730537853604021852915124001381737150018406834723122725299308717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH3)) = N3.frac (18380158807121368950979616784261147937429959087171991587079492618287978592) (91897841683652689268020109264575620006908685750092034173615613626496543585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91897841683652689268020109264575620006908685750092034173615613626496543585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91897841683652689268020109264575620006908685750092034173615613626496543585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18380158807121368950979616784261147937429959087171991587079492618287978592 : Int) * 91897841683652689268020109264575620006908685750092034173615613626496543585 = (18380158807121368950979616784261147937429959087171991587079492618287978592 : Int) * 91897841683652689268020109264575620006908685750092034173615613626496543585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH3)) = q11EdgeS001G023082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 2 3 q11EdgeS001G023082P06LogH3 q11EdgeS001G023082P06LogH2 q11EdgeS001G023082P06LogH3_exact hBridge32
theorem q11EdgeS001G023082P06LogH1_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 1 5 = q11EdgeS001G023082P06LogH1 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH1 = N3.frac (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631) (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P06LogH2 = N3.frac (18380158807121368950979616784261147937429959087171991587079492618287978592) (91897841683652689268020109264575620006908685750092034173615613626496543585) := rfl
  have hInt19 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91897841683652689268020109264575620006908685750092034173615613626496543585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13412498458563918025 : Int) * (18380158807121368950979616784261147937429959087171991587079492618287978592 : Int) * (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) = (49304770333735076665512285204493262538465320873761150169352299959462475692088809380968584160 : Int) * 298218117386023558002889 * 91897841683652689268020109264575620006908685750092034173615613626496543585 := rfl
  have hBridge23 : ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH2) = N3.frac (49304770333735076665512285204493262538465320873761150169352299959462475692088809380968584160) (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 + (49304770333735076665512285204493262538465320873761150169352299959462475692088809380968584160 : Int) * 3) * (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) = (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631 : Int) * 3 * 5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH2)) = N3.frac (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631) (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631 : Int) * 5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 = (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631 : Int) * 5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH2)) = q11EdgeS001G023082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 1 4 q11EdgeS001G023082P06LogH2 q11EdgeS001G023082P06LogH1 q11EdgeS001G023082P06LogH2_exact hBridge32
theorem q11EdgeS001G023082P06LogH0_exact : hsum (q11EdgeS001G023082P06LogY ^ 2) 0 6 = q11EdgeS001G023082P06LogH0 := by
  have hBridge1 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt2 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge6 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge8 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P06LogH0 = N3.frac (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932) (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P06LogH1 = N3.frac (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631) (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413) := rfl
  have hInt19 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13412498458563918025 : Int) * (1827089394019516834743657493295178294310764435062567989717481647618762483682904340952762564878631 : Int) * (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) = (24505833680945252610478279699004618926173665843828529312066606546519653742964123126732992294488771728531289958223775 : Int) * 298218117386023558002889 * 5481120267747549299000975943029921403144677909225082685701936885956409063621636756430144788883413 := rfl
  have hBridge23 : ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH1) = N3.frac (24505833680945252610478279699004618926173665843828529312066606546519653742964123126732992294488771728531289958223775) (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 + (24505833680945252610478279699004618926173665843828529312066606546519653742964123126732992294488771728531289958223775 : Int) * 1) * (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) = (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932 : Int) * 1 * 1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH1)) = N3.frac (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932) (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932 : Int) * 1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 = (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932 : Int) * 1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P06LogY ^ 2) * q11EdgeS001G023082P06LogH1)) = q11EdgeS001G023082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 0 5 q11EdgeS001G023082P06LogH1 q11EdgeS001G023082P06LogH0 q11EdgeS001G023082P06LogH1_exact hBridge32
theorem q11EdgeS001G023082P06LogP0_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P06LogP0 := by
  have hBridge1 : q11EdgeS001G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P06LogP1_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P06LogP1 := by
  have hBridge1 : q11EdgeS001G023082P06LogP1 = N3.frac (13412498458563918025) (298218117386023558002889) := rfl
  have hBridge2 : q11EdgeS001G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt4 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge8 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge10 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13412498458563918025 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 1 * 298218117386023558002889 := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogP0 * (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13412498458563918025 : Int) * 298218117386023558002889 = (13412498458563918025 : Int) * 298218117386023558002889 := rfl
  have hBridge19 : (q11EdgeS001G023082P06LogP0 * (q11EdgeS001G023082P06LogY ^ 2)) = q11EdgeS001G023082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 0 q11EdgeS001G023082P06LogP0 q11EdgeS001G023082P06LogP1 q11EdgeS001G023082P06LogP0_exact hBridge19
theorem q11EdgeS001G023082P06LogP2_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P06LogP2 := by
  have hBridge1 : q11EdgeS001G023082P06LogP2 = N3.frac (179895114900979477045819814438919900625) (88934045537264126319537863613235808118132346321) := rfl
  have hBridge2 : q11EdgeS001G023082P06LogP1 = N3.frac (13412498458563918025) (298218117386023558002889) := rfl
  have hBridge3 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt4 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge8 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge10 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge9.trans hBridge8
  have hInt11 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88934045537264126319537863613235808118132346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13412498458563918025 : Int) * (13412498458563918025 : Int) * (88934045537264126319537863613235808118132346321 : Int) = (179895114900979477045819814438919900625 : Int) * 298218117386023558002889 * 298218117386023558002889 := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogP1 * (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (179895114900979477045819814438919900625) (88934045537264126319537863613235808118132346321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88934045537264126319537863613235808118132346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88934045537264126319537863613235808118132346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179895114900979477045819814438919900625 : Int) * 88934045537264126319537863613235808118132346321 = (179895114900979477045819814438919900625 : Int) * 88934045537264126319537863613235808118132346321 := rfl
  have hBridge19 : (q11EdgeS001G023082P06LogP1 * (q11EdgeS001G023082P06LogY ^ 2)) = q11EdgeS001G023082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 1 q11EdgeS001G023082P06LogP1 q11EdgeS001G023082P06LogP2 q11EdgeS001G023082P06LogP1_exact hBridge19
theorem q11EdgeS001G023082P06LogP3_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P06LogP3 := by
  have hBridge1 : q11EdgeS001G023082P06LogP3 = N3.frac (2412842951312566156468813073769070846582587929743646265625) (26521743631645797768548372082128606062599909307385868448373914466521369) := rfl
  have hBridge2 : q11EdgeS001G023082P06LogP2 = N3.frac (179895114900979477045819814438919900625) (88934045537264126319537863613235808118132346321) := rfl
  have hBridge3 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt4 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge8 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge10 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge9.trans hBridge8
  have hInt11 : (88934045537264126319537863613235808118132346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26521743631645797768548372082128606062599909307385868448373914466521369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179895114900979477045819814438919900625 : Int) * (13412498458563918025 : Int) * (26521743631645797768548372082128606062599909307385868448373914466521369 : Int) = (2412842951312566156468813073769070846582587929743646265625 : Int) * 88934045537264126319537863613235808118132346321 * 298218117386023558002889 := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogP2 * (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (2412842951312566156468813073769070846582587929743646265625) (26521743631645797768548372082128606062599909307385868448373914466521369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26521743631645797768548372082128606062599909307385868448373914466521369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26521743631645797768548372082128606062599909307385868448373914466521369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2412842951312566156468813073769070846582587929743646265625 : Int) * 26521743631645797768548372082128606062599909307385868448373914466521369 = (2412842951312566156468813073769070846582587929743646265625 : Int) * 26521743631645797768548372082128606062599909307385868448373914466521369 := rfl
  have hBridge19 : (q11EdgeS001G023082P06LogP2 * (q11EdgeS001G023082P06LogY ^ 2)) = q11EdgeS001G023082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 2 q11EdgeS001G023082P06LogP2 q11EdgeS001G023082P06LogP3 q11EdgeS001G023082P06LogP2_exact hBridge19
theorem q11EdgeS001G023082P06LogP4_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P06LogP4 := by
  have hBridge1 : q11EdgeS001G023082P06LogP4 = N3.frac (32362252365236608281400295541655637020535748915225998857722646664659875390625) (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041) := rfl
  have hBridge2 : q11EdgeS001G023082P06LogP3 = N3.frac (2412842951312566156468813073769070846582587929743646265625) (26521743631645797768548372082128606062599909307385868448373914466521369) := rfl
  have hBridge3 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt4 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge8 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge10 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge9.trans hBridge8
  have hInt11 : (26521743631645797768548372082128606062599909307385868448373914466521369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2412842951312566156468813073769070846582587929743646265625 : Int) * (13412498458563918025 : Int) * (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 : Int) = (32362252365236608281400295541655637020535748915225998857722646664659875390625 : Int) * 26521743631645797768548372082128606062599909307385868448373914466521369 * 298218117386023558002889 := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogP3 * (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (32362252365236608281400295541655637020535748915225998857722646664659875390625) (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32362252365236608281400295541655637020535748915225998857722646664659875390625 : Int) * 7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 = (32362252365236608281400295541655637020535748915225998857722646664659875390625 : Int) * 7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 := rfl
  have hBridge19 : (q11EdgeS001G023082P06LogP3 * (q11EdgeS001G023082P06LogY ^ 2)) = q11EdgeS001G023082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 3 q11EdgeS001G023082P06LogP3 q11EdgeS001G023082P06LogP4 q11EdgeS001G023082P06LogP3_exact hBridge19
theorem q11EdgeS001G023082P06LogP5_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P06LogP5 := by
  have hBridge1 : q11EdgeS001G023082P06LogP5 = N3.frac (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625) (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449) := rfl
  have hBridge2 : q11EdgeS001G023082P06LogP4 = N3.frac (32362252365236608281400295541655637020535748915225998857722646664659875390625) (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041) := rfl
  have hBridge3 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt4 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge8 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge10 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge9.trans hBridge8
  have hInt11 : (7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32362252365236608281400295541655637020535748915225998857722646664659875390625 : Int) * (13412498458563918025 : Int) * (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 : Int) = (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625 : Int) * 7909264455624169262627670913463090047827818050829845145313040239475337754143775983304682235041 * 298218117386023558002889 := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogP4 * (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625) (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625 : Int) * 2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 = (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625 : Int) * 2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 := rfl
  have hBridge19 : (q11EdgeS001G023082P06LogP4 * (q11EdgeS001G023082P06LogY ^ 2)) = q11EdgeS001G023082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 4 q11EdgeS001G023082P06LogP4 q11EdgeS001G023082P06LogP5 q11EdgeS001G023082P06LogP4_exact hBridge19
theorem q11EdgeS001G023082P06LogP6_exact : (q11EdgeS001G023082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P06LogP6 := by
  have hBridge1 : q11EdgeS001G023082P06LogP6 = N3.frac (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625) (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161) := rfl
  have hBridge2 : q11EdgeS001G023082P06LogP5 = N3.frac (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625) (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449) := rfl
  have hBridge3 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hInt4 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge8 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge10 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge9.trans hBridge8
  have hInt11 : (2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434058659964392518817787300832946405201210198718081286370884897485928632676137794383277353515625 : Int) * (13412498458563918025 : Int) * (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 : Int) = (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625 : Int) * 2358685955864432223535927286474700843332515302542966069142982477693178532644017127369099672819221841042686322855033449 * 298218117386023558002889 := rfl
  have hBridge15 : (q11EdgeS001G023082P06LogP5 * (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625) (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625 : Int) * 703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 = (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625 : Int) * 703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 := rfl
  have hBridge19 : (q11EdgeS001G023082P06LogP5 * (q11EdgeS001G023082P06LogY ^ 2)) = q11EdgeS001G023082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06LogY ^ 2) 5 q11EdgeS001G023082P06LogP5 q11EdgeS001G023082P06LogP6 q11EdgeS001G023082P06LogP5_exact hBridge19
def q11EdgeS001G023082P06LogPositive : QI := ⟨((747375689231 : Rat) / 1099511627776), ((747375689233 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P06LogPositive_exact : logPos q11EdgeS001G023082P06LogArgument q11EdgeS001G023082P06LogK = q11EdgeS001G023082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P06LogArgument q11EdgeS001G023082P06LogK q11EdgeS001G023082P06LogDown q11EdgeS001G023082P06LogUp q11EdgeS001G023082P06LogY q11EdgeS001G023082P06LogH0 q11EdgeS001G023082P06LogP6 q11EdgeS001G023082P06LogPositive
    q11EdgeS001G023082P06LogDown_exact q11EdgeS001G023082P06LogUp_exact q11EdgeS001G023082P06LogY_exact q11EdgeS001G023082P06LogH0_exact q11EdgeS001G023082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06LogDown = N3.frac (271215599139) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G023082P06LogUp = N3.frac (1084862396557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P06LogY = N3.frac (-3662307805) (546093506083) := rfl
  have hBridge7 : q11EdgeS001G023082P06LogH0 = N3.frac (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932) (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157) := rfl
  have hBridge8 : q11EdgeS001G023082P06LogP6 = N3.frac (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625) (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271215599139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271215599138 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546093506083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546093506082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3662307805 : Int) * 1 < (0 : Int) * 546093506083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3662307804 rfl
  have hBridge16 : q11EdgeS001G023082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082P06LogY) = N3.frac (3662307805) (546093506083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3662307805) (546093506083))
  have hInt18 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3662307805 : Int) * (1634593873247732476163008087806666689048359278328119314445398923647919242776046833389912806256015224614310153028496403932 : Int) * (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) = (-5986385900000351346003760972252480746335314207465238716264633724414373714828406184969412278620857385303816188127006767534596289260 : Int) * 546093506083 * 1634569367414051530910397609526967684429433104662275485916086857041372723122303869266786073263720735842581621738538180157 := rfl
  have hBridge22 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0) = N3.frac (-5986385900000351346003760972252480746335314207465238716264633724414373714828406184969412278620857385303816188127006767534596289260) (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5986385900000351346003760972252480746335314207465238716264633724414373714828406184969412278620857385303816188127006767534596289260 : Int) * (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) = (-11972771800000702692007521944504961492670628414930477432529267448828747429656812369938824557241714770607632376254013535069192578520 : Int) * 1 * 892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) = N3.frac (-11972771800000702692007521944504961492670628414930477432529267448828747429656812369938824557241714770607632376254013535069192578520) (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384123747802030276367164724733651283953161726705098051216512452430708027952221900886644273888330428815722320540004070600453379075424869201898839750101363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3662307805 : Int) * (5821811107698734495811574954930377724913670961792055013039108034425234691359338920390906654651115049628008056640625 : Int) * (384123747802030276367164724733651283953161726705098051216512452430708027952221900886644273888330428815722320540004070600453379075424869201898839750101363 : Int) = (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * 546093506083 * 703402885262744429871240653527087190284979308857492197648181884854548941494452304918280300114232019280304466648865075258004583978719733634161 := rfl
  have hBridge32 : ((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) = N3.frac (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125) (384123747802030276367164724733651283953161726705098051216512452430708027952221900886644273888330428815722320540004070600453379075424869201898839750101363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546093506083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3662307805 : Int) * (-3662307805 : Int) * (298218117386023558002889 : Int) = (13412498458563918025 : Int) * 546093506083 * 546093506083 := rfl
  have hBridge37 : (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) = N3.frac (13412498458563918025) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082P06LogY ^ 2) = (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogY) := pow_two q11EdgeS001G023082P06LogY
  have hBridge39 : (q11EdgeS001G023082P06LogY ^ 2) = N3.frac (13412498458563918025) (298218117386023558002889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298218117386023558002889 - (13412498458563918025 : Int) * 1) * (298218117386023558002889 : Int) = (298204704887564994084864 : Int) * 1 * 298218117386023558002889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2)) = N3.frac (298204704887564994084864) (298218117386023558002889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (384123747802030276367164724733651283953161726705098051216512452430708027952221900886644273888330428815722320540004070600453379075424869201898839750101363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298218117386023558002889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (384106471657909818629668145199821896850128264863672703829716360005357725082476087263623966736531310671665208590083423797116066248783225315308904474738688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298204704887564994084864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * 298218117386023558002889 * (384106471657909818629668145199821896850128264863672703829716360005357725082476087263623966736531310671665208590083423797116066248783225315308904474738688 : Int) = (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * 384123747802030276367164724733651283953161726705098051216512452430708027952221900886644273888330428815722320540004070600453379075424869201898839750101363 * (298204704887564994084864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))) = N3.frac (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125) (384106471657909818629668145199821896850128264863672703829716360005357725082476087263623966736531310671665208590083423797116066248783225315308904474738688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (384106471657909818629668145199821896850128264863672703829716360005357725082476087263623966736531310671665208590083423797116066248783225315308904474738688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * (192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 : Int) = (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * 1 * 384106471657909818629668145199821896850128264863672703829716360005357725082476087263623966736531310671665208590083423797116066248783225315308904474738688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2)))) = N3.frac (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125) (192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G023082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G023082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G023082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1084862396557 : Int) * 274877906944 - (271215599139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G023082P06LogUp - q11EdgeS001G023082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084862396556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271215599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1084862396556 : Int) = (1 : Int) * 1099511627776 * (271215599139 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082P06LogUp - q11EdgeS001G023082P06LogDown) / q11EdgeS001G023082P06LogDown) = N3.frac (1) (1084862396556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11972771800000702692007521944504961492670628414930477432529267448828747429656812369938824557241714770607632376254013535069192578520 : Int) * 192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 - (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * 892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031) * (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 : Int) = (-198352048961409437661619803758254357069822902839401616183153125471056995423769779680640029728206804004580761562527626539921110823198043840995039457044585 : Int) * 892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 * 192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) = N3.frac (-198352048961409437661619803758254357069822902839401616183153125471056995423769779680640029728206804004580761562527626539921110823198043840995039457044585) (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-198352048961409437661619803758254357069822902839401616183153125471056995423769779680640029728206804004580761562527626539921110823198043840995039457044585 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488) * (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 : Int) = (4793156237040604003620575117056067365588564310156636802509297315540406598563877045999120126172060102106062788133734820966984265218550880771205027473444386479851524699523 : Int) * 14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogK : Rat) * L2.lo)) = N3.frac (4793156237040604003620575117056067365588564310156636802509297315540406598563877045999120126172060102106062788133734820966984265218550880771205027473444386479851524699523) (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4929366386276509339080741196731047676243312732417133032481359953402090805225109786549840906452151820286370176906070605396322850192718058213130940759146496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11972771800000702692007521944504961492670628414930477432529267448828747429656812369938824557241714770607632376254013535069192578520 : Int) * 192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 + (21321264258960770932633470766784045573549480114572899861242502124713745699122072987787891092355218198205616252437843017578125 : Int) * 892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031) * (4929366386276509339080741196731047676243312732417133032481359953402090805225109786549840906452151820286370176906070605396322850192718058213130940759146496 : Int) = (-66117349653803145887206600158259887063288059737949039366136702381479019259847733683098234174096655446593840481064132772405836099844380321855738250004445 : Int) * 892627716787010811674892679506163785929509051525129913728738358893279226557060122784416077249701363322064082981298404721094429395031 * 192053235828954909314834072599910948425064132431836351914858180002678862541238043631811983368265655335832604295041711898558033124391612657654452237369344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) = N3.frac (-66117349653803145887206600158259887063288059737949039366136702381479019259847733683098234174096655446593840481064132772405836099844380321855738250004445) (4929366386276509339080741196731047676243312732417133032481359953402090805225109786549840906452151820286370176906070605396322850192718058213130940759146496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4929366386276509339080741196731047676243312732417133032481359953402090805225109786549840906452151820286370176906070605396322850192718058213130940759146496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084862396556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-66117349653803145887206600158259887063288059737949039366136702381479019259847733683098234174096655446593840481064132772405836099844380321855738250004445 : Int) * 1084862396556 + (1 : Int) * 4929366386276509339080741196731047676243312732417133032481359953402090805225109786549840906452151820286370176906070605396322850192718058213130940759146496) * (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 : Int) = (-198352048947778124413252292443696713482170728934782988897925087049801563853188196490152487748015080970024803287690605778120950689243105141284764225902487 : Int) * 4929366386276509339080741196731047676243312732417133032481359953402090805225109786549840906452151820286370176906070605396322850192718058213130940759146496 * 1084862396556 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogUp - q11EdgeS001G023082P06LogDown) / q11EdgeS001G023082P06LogDown)) = N3.frac (-198352048947778124413252292443696713482170728934782988897925087049801563853188196490152487748015080970024803287690605778120950689243105141284764225902487) (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-198352048947778124413252292443696713482170728934782988897925087049801563853188196490152487748015080970024803287690605778120950689243105141284764225902487 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488) * (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 : Int) = (4793156237047103920299554804972530822507707222780429341301887445687628559903839844618721287363937015364713320376602040998083236902374061215874390391211077771011818670717 : Int) * 14788099158829528017242223590193143028729938197251399097444079860206272415675329359649522719356455460859110530718211816188968550578154174639392822277439488 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogUp - q11EdgeS001G023082P06LogDown) / q11EdgeS001G023082P06LogDown)) + ((q11EdgeS001G023082P06LogK : Rat) * L2.hi)) = N3.frac (4793156237047103920299554804972530822507707222780429341301887445687628559903839844618721287363937015364713320376602040998083236902374061215874390391211077771011818670717) (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747375689231 : Int) * 7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 ≤ (4793156237040604003620575117056067365588564310156636802509297315540406598563877045999120126172060102106062788133734820966984265218550880771205027473444386479851524699523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1193165117138656915752905723958697851962923636618525455427120171600923393079304937103367340472095228507480990860525108486974187158475445470167823807196549168003020750848 rfl
  have hInt115 : (4793156237040604003620575117056067365588564310156636802509297315540406598563877045999120126172060102106062788133734820966984265218550880771205027473444386479851524699523 : Int) * 1099511627776 < ((747375689231 : Int)+1) * 7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5858350060983638472107499048891883807702154620585243798038570374533201560989512849899922225261077884771437528502025539338728742613975084886903491136803450831996979249151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogK : Rat) * L2.lo))) = N3.frac (747375689231) 1099511627776 := root129_rdn_cert (747375689231 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747375689233 : Int)-1) * 7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 < (4793156237047103920299554804972530822507707222780429341301887445687628559903839844618721287363937015364713320376602040998083236902374061215874390391211077771011818670717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288383907129690231763714377494990066057718813779155847325138862744637268532645712080422940392125334712271733323558158901427995065807638943644081000534533174197215035391 rfl
  have hInt119 : (4793156237047103920299554804972530822507707222780429341301887445687628559903839844618721287363937015364713320376602040998083236902374061215874390391211077771011818670717 : Int) * 1099511627776 ≤ (747375689233 : Int) * 7051515178122295387860404772850581659665078257203769253465690546134124954068817787003289565733173113278918519362550647825702929772450530357071314944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5763131270992605156096690395355591593607359443424613406140551683389487685536172074922866625341047778566646786038992488924274934706642891413427233943465466825802784964608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogUp - q11EdgeS001G023082P06LogDown) / q11EdgeS001G023082P06LogDown)) + ((q11EdgeS001G023082P06LogK : Rat) * L2.hi))) = N3.frac (747375689233) 1099511627776 := root129_rup_cert (747375689233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082P06LogPositive.lo = N3.frac (747375689231) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G023082P06LogPositive.hi = N3.frac (747375689233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747375689231 : Int) * 1099511627776 = (747375689231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogK : Rat) * L2.lo))) = q11EdgeS001G023082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747375689233 : Int) * 1099511627776 = (747375689233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082P06LogY * q11EdgeS001G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P06LogY) * q11EdgeS001G023082P06LogP6) / ((1 : Rat) - (q11EdgeS001G023082P06LogY ^ 2))))) + ((q11EdgeS001G023082P06LogUp - q11EdgeS001G023082P06LogDown) / q11EdgeS001G023082P06LogDown)) + ((q11EdgeS001G023082P06LogK : Rat) * L2.hi))) = q11EdgeS001G023082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082P06LogValue : QI := ⟨((747375689231 : Rat) / 1099511627776), ((747375689233 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P06LogValue_exact : logI q11EdgeS001G023082P06LogArgument = q11EdgeS001G023082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P06LogArgument q11EdgeS001G023082P06LogK q11EdgeS001G023082P06LogPositive q11EdgeS001G023082P06LogValue q11EdgeS001G023082P06LogK_exact q11EdgeS001G023082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06LogArgument = N3.frac (193627053353179403695048401339375875090161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (193627053353179403695048401339375875090161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193627053353179403695048401339375875090160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P06LogPositive.lo = N3.frac (747375689231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P06LogPositive.hi = N3.frac (747375689233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082P06LogValue.lo = N3.frac (747375689231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P06LogValue.hi = N3.frac (747375689233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747375689231 : Int) * 1099511627776 = (747375689231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P06LogPositive.lo = q11EdgeS001G023082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747375689233 : Int) * 1099511627776 = (747375689233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082P06LogPositive.hi = q11EdgeS001G023082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P06AtanMagnitude : Rat := ((438646039377403233369 : Rat) / 34881305762500000000)
def q11EdgeS001G023082P06AtanReduced : Rat := ((34881305762500000000 : Rat) / 438646039377403233369)
def q11EdgeS001G023082P06AtanRatio : Rat := ((34881305762500000000 : Rat) / 438646039377403233369)
def q11EdgeS001G023082P06AtanDown : Rat := ((87433597559 : Rat) / 1099511627776)
def q11EdgeS001G023082P06AtanUp : Rat := ((10929199695 : Rat) / 137438953472)
def q11EdgeS001G023082P06AtanIndex : Nat := 0
theorem q11EdgeS001G023082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P06AtanArgument = q11EdgeS001G023082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P06AtanArgument = N3.frac (438646039377403233369) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (438646039377403233369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438646039377403233369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P06AtanMagnitude = N3.frac (438646039377403233369) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438646039377403233369 : Int) * 34881305762500000000 = (438646039377403233369 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082P06AtanArgument = q11EdgeS001G023082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P06AtanMagnitude = q11EdgeS001G023082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P06AtanMagnitude = N3.frac (438646039377403233369) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (438646039377403233369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403764733614903233368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (438646039377403233369 : Int) = (34881305762500000000 : Int) * 1 * (438646039377403233369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P06AtanMagnitude) = N3.frac (34881305762500000000) (438646039377403233369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P06AtanReduced = N3.frac (34881305762500000000) (438646039377403233369) := rfl
  have hInt14 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 438646039377403233369 = (34881305762500000000 : Int) * 438646039377403233369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P06AtanMagnitude) = q11EdgeS001G023082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P06AtanIndex_exact : atIdx q11EdgeS001G023082P06AtanReduced = q11EdgeS001G023082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P06AtanReduced = N3.frac (34881305762500000000) (438646039377403233369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (438646039377403233369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438646039377403233368 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 438646039377403233369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159595593277403233368 rfl
  have hBridge13 : q11EdgeS001G023082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P06AtanIndex]
theorem q11EdgeS001G023082P06AtanRatio_exact : (q11EdgeS001G023082P06AtanReduced - (q11EdgeS001G023082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P06AtanReduced * ((q11EdgeS001G023082P06AtanIndex : Rat) / 4)) = q11EdgeS001G023082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P06AtanReduced = N3.frac (34881305762500000000) (438646039377403233369) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 438646039377403233369) * (438646039377403233369 : Int) = (34881305762500000000 : Int) * 438646039377403233369 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P06AtanReduced - ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (438646039377403233369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 438646039377403233369 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P06AtanReduced * ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P06AtanReduced * ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (438646039377403233369 : Int) = (34881305762500000000 : Int) * 438646039377403233369 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P06AtanReduced - ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P06AtanReduced * ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (438646039377403233369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P06AtanRatio = N3.frac (34881305762500000000) (438646039377403233369) := rfl
  have hInt35 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (438646039377403233369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 438646039377403233369 = (34881305762500000000 : Int) * 438646039377403233369 := rfl
  have hBridge38 : ((q11EdgeS001G023082P06AtanReduced - ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P06AtanReduced * ((q11EdgeS001G023082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P06AtanDown_exact : rdn q11EdgeS001G023082P06AtanRatio = q11EdgeS001G023082P06AtanDown := by
  have hBridge1 : q11EdgeS001G023082P06AtanRatio = N3.frac (34881305762500000000) (438646039377403233369) := rfl
  have hInt2 : 0 < (438646039377403233369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87433597559 : Int) * 438646039377403233369 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105602634349494253729 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((87433597559 : Int)+1) * 438646039377403233369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333043405027908979639 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P06AtanRatio) = N3.frac (87433597559) 1099511627776 := root129_rdn_cert (87433597559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87433597559 : Int) * 1099511627776 = (87433597559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P06AtanRatio) = q11EdgeS001G023082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P06AtanUp_exact : rup q11EdgeS001G023082P06AtanRatio = q11EdgeS001G023082P06AtanUp := by
  have hBridge1 : q11EdgeS001G023082P06AtanRatio = N3.frac (34881305762500000000) (438646039377403233369) := rfl
  have hInt2 : 0 < (438646039377403233369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87433597560 : Int)-1) * 438646039377403233369 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105602634349494253728 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (87433597560 : Int) * 438646039377403233369 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333043405027908979640 rfl
  have hBridge5 : (rup q11EdgeS001G023082P06AtanRatio) = N3.frac (87433597560) 1099511627776 := root129_rup_cert (87433597560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P06AtanUp = N3.frac (10929199695) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87433597560 : Int) * 137438953472 = (10929199695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P06AtanRatio) = q11EdgeS001G023082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P06AtanH0 : Rat := ((115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729 : Rat) / (45 * 2 ^ 400))
def q11EdgeS001G023082P06AtanH1 : Rat := ((31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911 : Rat) / (45 * 2 ^ 320))
def q11EdgeS001G023082P06AtanH2 : Rat := ((15830150859131052067483302344486699901219747773205522167497011203827006409 : Rat) / (45 * 2 ^ 240))
def q11EdgeS001G023082P06AtanH3 : Rat := ((13089156872434380611694899062220826787658338783805 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G023082P06AtanH4 : Rat := ((1202671119083812580449237 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G023082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P06AtanP1 : Rat := ((7644633982109170758481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G023082P06AtanP2 : Rat := ((58440428720418317304261052857191316833427361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G023082P06AtanP3 : Rat := ((446755687325138631648775562062894840133794645663213950135188198641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G023082P06AtanP4 : Rat := ((3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G023082P06AtanP5 : Rat := ((26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G023082P06AtanP6 : Rat := ((199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G023082P06AtanH6_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 6 0 = q11EdgeS001G023082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P06AtanH5_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 5 1 = q11EdgeS001G023082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7644633982109170758481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH6)) = q11EdgeS001G023082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P06AtanDown ^ 2) 5 0 q11EdgeS001G023082P06AtanH6 q11EdgeS001G023082P06AtanH5 q11EdgeS001G023082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ecd9662a9d16370 : q11EdgeS001G023082P06AtanH4 = N3.frac (1202671119083812580449237) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanH4_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 4 2 = q11EdgeS001G023082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH4 = N3.frac (1202671119083812580449237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ecd9662a9d16370
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7644633982109170758481 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-694966725646288250771 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH5) = N3.frac (-694966725646288250771) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-694966725646288250771 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202671119083812580449237 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH5)) = N3.frac (1202671119083812580449237) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202671119083812580449237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202671119083812580449237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH5)) = q11EdgeS001G023082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P06AtanDown ^ 2) 4 1 q11EdgeS001G023082P06AtanH5 q11EdgeS001G023082P06AtanH4 q11EdgeS001G023082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccfd6299eeebdda2 : q11EdgeS001G023082P06AtanH3 = N3.frac (13089156872434380611694899062220826787658338783805) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanH3_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 3 3 = q11EdgeS001G023082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH3 = N3.frac (13089156872434380611694899062220826787658338783805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccfd6299eeebdda2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P06AtanH4 = N3.frac (1202671119083812580449237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ecd9662a9d16370
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7644633982109170758481 : Int) * (1202671119083812580449237 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-9193980506249378876894918889388627035007728997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH4) = N3.frac (-9193980506249378876894918889388627035007728997) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-9193980506249378876894918889388627035007728997 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13089156872434380611694899062220826787658338783805 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH4)) = N3.frac (13089156872434380611694899062220826787658338783805) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13089156872434380611694899062220826787658338783805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13089156872434380611694899062220826787658338783805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH4)) = q11EdgeS001G023082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P06AtanDown ^ 2) 3 2 q11EdgeS001G023082P06AtanH4 q11EdgeS001G023082P06AtanH3 q11EdgeS001G023082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca0c9d234ceb0e6e : q11EdgeS001G023082P06AtanH2 = N3.frac (15830150859131052067483302344486699901219747773205522167497011203827006409) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanH2_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 2 4 = q11EdgeS001G023082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH2 = N3.frac (15830150859131052067483302344486699901219747773205522167497011203827006409) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca0c9d234ceb0e6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P06AtanH3 = N3.frac (13089156872434380611694899062220826787658338783805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccfd6299eeebdda2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7644633982109170758481 : Int) * (13089156872434380611694899062220826787658338783805 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-14294544774881379753275032439913348245521459735009691119488921561314315 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH3) = N3.frac (-14294544774881379753275032439913348245521459735009691119488921561314315) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-14294544774881379753275032439913348245521459735009691119488921561314315 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15830150859131052067483302344486699901219747773205522167497011203827006409 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH3)) = N3.frac (15830150859131052067483302344486699901219747773205522167497011203827006409) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15830150859131052067483302344486699901219747773205522167497011203827006409 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15830150859131052067483302344486699901219747773205522167497011203827006409 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH3)) = q11EdgeS001G023082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P06AtanDown ^ 2) 2 3 q11EdgeS001G023082P06AtanH3 q11EdgeS001G023082P06AtanH2 q11EdgeS001G023082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc1e30f533a2a398 : q11EdgeS001G023082P06AtanH1 = N3.frac (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanH1_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 1 5 = q11EdgeS001G023082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH1 = N3.frac (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc1e30f533a2a398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P06AtanH2 = N3.frac (15830150859131052067483302344486699901219747773205522167497011203827006409) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca0c9d234ceb0e6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-7644633982109170758481 : Int) * (15830150859131052067483302344486699901219747773205522167497011203827006409 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-121015709199627925202654201059029951725650785653348551473158305355933969481995539817582178104729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH2) = N3.frac (-121015709199627925202654201059029951725650785653348551473158305355933969481995539817582178104729) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-121015709199627925202654201059029951725650785653348551473158305355933969481995539817582178104729 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH2)) = N3.frac (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH2)) = q11EdgeS001G023082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P06AtanDown ^ 2) 1 4 q11EdgeS001G023082P06AtanH2 q11EdgeS001G023082P06AtanH1 q11EdgeS001G023082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2bb4b152c7935db5 : q11EdgeS001G023082P06AtanH0 = N3.frac (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanH0_exact : hsum (-q11EdgeS001G023082P06AtanDown ^ 2) 0 6 = q11EdgeS001G023082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge8 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (-7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P06AtanH0 = N3.frac (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bb4b152c7935db5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P06AtanH1 = N3.frac (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc1e30f533a2a398
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-7644633982109170758481 : Int) * (31918789829614023310722671391484251767314917049696442997732465811977361917227612710526849125943911 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-244007465399267951040385270377465345254310027223425145144092516543765598182962849490533862771902952268777950658933559191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH1) = N3.frac (-244007465399267951040385270377465345254310027223425145144092516543765598182962849490533862771902952268777950658933559191) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-244007465399267951040385270377465345254310027223425145144092516543765598182962849490533862771902952268777950658933559191 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH1)) = N3.frac (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P06AtanDown ^ 2)) * q11EdgeS001G023082P06AtanH1)) = q11EdgeS001G023082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P06AtanDown ^ 2) 0 5 q11EdgeS001G023082P06AtanH1 q11EdgeS001G023082P06AtanH0 q11EdgeS001G023082P06AtanH1_exact hBridge33
theorem q11EdgeS001G023082P06AtanP0_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f25f9a6c0c3a1d5 : q11EdgeS001G023082P06AtanP1 = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanP1_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP1 = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f25f9a6c0c3a1d5
  have hBridge2 : q11EdgeS001G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge10 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7644633982109170758481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06AtanP0 * (q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7644633982109170758481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7644633982109170758481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P06AtanP0 * (q11EdgeS001G023082P06AtanDown ^ 2)) = q11EdgeS001G023082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06AtanDown ^ 2) 0 q11EdgeS001G023082P06AtanP0 q11EdgeS001G023082P06AtanP1 q11EdgeS001G023082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d88f8e65da2b536 : q11EdgeS001G023082P06AtanP2 = N3.frac (58440428720418317304261052857191316833427361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanP2_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP2 = N3.frac (58440428720418317304261052857191316833427361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d88f8e65da2b536
  have hBridge2 : q11EdgeS001G023082P06AtanP1 = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f25f9a6c0c3a1d5
  have hBridge3 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge10 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7644633982109170758481 : Int) * (7644633982109170758481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58440428720418317304261052857191316833427361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06AtanP1 * (q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (58440428720418317304261052857191316833427361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58440428720418317304261052857191316833427361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58440428720418317304261052857191316833427361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P06AtanP1 * (q11EdgeS001G023082P06AtanDown ^ 2)) = q11EdgeS001G023082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06AtanDown ^ 2) 1 q11EdgeS001G023082P06AtanP1 q11EdgeS001G023082P06AtanP2 q11EdgeS001G023082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_069cff11c2f87610 : q11EdgeS001G023082P06AtanP3 = N3.frac (446755687325138631648775562062894840133794645663213950135188198641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanP3_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP3 = N3.frac (446755687325138631648775562062894840133794645663213950135188198641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_069cff11c2f87610
  have hBridge2 : q11EdgeS001G023082P06AtanP2 = N3.frac (58440428720418317304261052857191316833427361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d88f8e65da2b536
  have hBridge3 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge10 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58440428720418317304261052857191316833427361 : Int) * (7644633982109170758481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (446755687325138631648775562062894840133794645663213950135188198641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06AtanP2 * (q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (446755687325138631648775562062894840133794645663213950135188198641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446755687325138631648775562062894840133794645663213950135188198641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (446755687325138631648775562062894840133794645663213950135188198641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P06AtanP2 * (q11EdgeS001G023082P06AtanDown ^ 2)) = q11EdgeS001G023082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06AtanDown ^ 2) 2 q11EdgeS001G023082P06AtanP2 q11EdgeS001G023082P06AtanP3 q11EdgeS001G023082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2e2e178f0414bee : q11EdgeS001G023082P06AtanP4 = N3.frac (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanP4_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP4 = N3.frac (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2e2e178f0414bee
  have hBridge2 : q11EdgeS001G023082P06AtanP3 = N3.frac (446755687325138631648775562062894840133794645663213950135188198641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_069cff11c2f87610
  have hBridge3 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge10 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446755687325138631648775562062894840133794645663213950135188198641 : Int) * (7644633982109170758481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06AtanP3 * (q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P06AtanP3 * (q11EdgeS001G023082P06AtanDown ^ 2)) = q11EdgeS001G023082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06AtanDown ^ 2) 3 q11EdgeS001G023082P06AtanP3 q11EdgeS001G023082P06AtanP4 q11EdgeS001G023082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9feb84940b9452c : q11EdgeS001G023082P06AtanP5 = N3.frac (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanP5_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP5 = N3.frac (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9feb84940b9452c
  have hBridge2 : q11EdgeS001G023082P06AtanP4 = N3.frac (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2e2e178f0414bee
  have hBridge3 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge10 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3415283709026294123604196212912727215884607293570601891527662901512793426595318063424321 : Int) * (7644633982109170758481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06AtanP4 * (q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P06AtanP4 * (q11EdgeS001G023082P06AtanDown ^ 2)) = q11EdgeS001G023082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06AtanDown ^ 2) 4 q11EdgeS001G023082P06AtanP4 q11EdgeS001G023082P06AtanP5 q11EdgeS001G023082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5f6643376c3db85 : q11EdgeS001G023082P06AtanP6 = N3.frac (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanP6_exact : (q11EdgeS001G023082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P06AtanP6 = N3.frac (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5f6643376c3db85
  have hBridge2 : q11EdgeS001G023082P06AtanP5 = N3.frac (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9feb84940b9452c
  have hBridge3 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87433597559 : Int) * (87433597559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644633982109170758481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P06AtanDown ^ 2) = (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanDown) := pow_two q11EdgeS001G023082P06AtanDown
  have hBridge10 : (q11EdgeS001G023082P06AtanDown ^ 2) = N3.frac (7644633982109170758481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26108593900566257301773750122474804940845749303571247345777776953167188083448227890458477472303695187712416401 : Int) * (7644633982109170758481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P06AtanP5 * (q11EdgeS001G023082P06AtanDown ^ 2)) = N3.frac (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P06AtanP5 * (q11EdgeS001G023082P06AtanDown ^ 2)) = q11EdgeS001G023082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P06AtanDown ^ 2) 5 q11EdgeS001G023082P06AtanP5 q11EdgeS001G023082P06AtanP6 q11EdgeS001G023082P06AtanP5_exact hBridge19
def q11EdgeS001G023082P06AtanSeries : QI := ⟨((159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Rat) / (585 * 2 ^ 520)), ((159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G023082P06AtanShifted : QI := ⟨((159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Rat) / (585 * 2 ^ 520)), ((159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G023082P06AtanPositive : QI := ⟨((57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241 : Rat) / (11157989501953125 * 2 ^ 520)), ((57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS001G023082P06AtanValue : QI := ⟨((1639858827775 : Rat) / 1099511627776), ((1639858827777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_995332942e81058c : q11EdgeS001G023082P06AtanSeries.lo = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efa19d9b311d8bf0 : q11EdgeS001G023082P06AtanSeries.hi = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanSeries_exact : atser q11EdgeS001G023082P06AtanRatio = q11EdgeS001G023082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P06AtanRatio q11EdgeS001G023082P06AtanDown q11EdgeS001G023082P06AtanUp q11EdgeS001G023082P06AtanH0 q11EdgeS001G023082P06AtanP6 q11EdgeS001G023082P06AtanSeries
    q11EdgeS001G023082P06AtanDown_exact q11EdgeS001G023082P06AtanUp_exact q11EdgeS001G023082P06AtanH0_exact q11EdgeS001G023082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06AtanDown = N3.frac (87433597559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P06AtanUp = N3.frac (10929199695) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G023082P06AtanH0 = N3.frac (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bb4b152c7935db5
  have hBridge7 : q11EdgeS001G023082P06AtanP6 = N3.frac (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5f6643376c3db85
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87433597559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87433597559 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (87433597559 : Int) * (115957237048511618583475977469758068999582450650091632932235578527785377392574890908843507034834299462346864788114703642729 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (10138558398153129819163344261434978098002445729179089760270236691179928386467329766492150948193887533440525849549408804628918702498511 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanH0) = N3.frac (10138558398153129819163344261434978098002445729179089760270236691179928386467329766492150948193887533440525849549408804628918702498511) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87433597559 : Int) * (199590644157357034610692467666877600597137256046538248206755748511360126532965077807351078205450982624644053336440332951798474246881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) = N3.frac (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) / (13 : Rat)) = N3.frac (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((10138558398153129819163344261434978098002445729179089760270236691179928386467329766492150948193887533440525849549408804628918702498511 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanH0) - ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) / (13 : Rat))) = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((10138558398153129819163344261434978098002445729179089760270236691179928386467329766492150948193887533440525849549408804628918702498511 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17450928057795929633228919456298395804721636932658564568810335540352074643002586560009056303640137134904229715040855300923514342572018964963479 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (159337945275575491646926345926615661811838117723976432897003601611898525780556155611848947711801463989997004580864326901699198219434567276983789736454955907723 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanH0) + ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) / (13 : Rat))) = N3.frac (159337945275575491646926345926615661811838117723976432897003601611898525780556155611848947711801463989997004580864326901699198219434567276983789736454955907723) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10929199695 : Int) * 1099511627776 - (87433597559 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G023082P06AtanUp - q11EdgeS001G023082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((159337945275575491646926345926615661811838117723976432897003601611898525780556155611848947711801463989997004580864326901699198219434567276983789736454955907723 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanH0) + ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P06AtanUp - q11EdgeS001G023082P06AtanDown)) = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P06AtanSeries.lo = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995332942e81058c
  have hBridge52 : q11EdgeS001G023082P06AtanSeries.hi = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa19d9b311d8bf0
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanH0) - ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) / (13 : Rat))) = q11EdgeS001G023082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanH0) + ((q11EdgeS001G023082P06AtanDown * q11EdgeS001G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P06AtanUp - q11EdgeS001G023082P06AtanDown)) = q11EdgeS001G023082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7d9413567a1ae62 : q11EdgeS001G023082P06AtanShifted.lo = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4e3edda4d9f205d : q11EdgeS001G023082P06AtanShifted.hi = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanShifted_exact : atanS q11EdgeS001G023082P06AtanReduced = q11EdgeS001G023082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P06AtanReduced q11EdgeS001G023082P06AtanRatio q11EdgeS001G023082P06AtanIndex q11EdgeS001G023082P06AtanSeries q11EdgeS001G023082P06AtanShifted
    q11EdgeS001G023082P06AtanIndex_exact q11EdgeS001G023082P06AtanRatio_exact q11EdgeS001G023082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06AtanSeries.lo = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995332942e81058c
  have hBridge5 : q11EdgeS001G023082P06AtanSeries.hi = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa19d9b311d8bf0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P06AtanSeries.lo) = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P06AtanSeries.hi) = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P06AtanShifted.lo = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d9413567a1ae62
  have hBridge17 : q11EdgeS001G023082P06AtanShifted.hi = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4e3edda4d9f205d
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P06AtanSeries.lo) = q11EdgeS001G023082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P06AtanSeries.hi) = q11EdgeS001G023082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f0793b8c901ad08b : q11EdgeS001G023082P06AtanPositive.lo = N3.frac (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_332733c0766f417e : q11EdgeS001G023082P06AtanPositive.hi = N3.frac (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P06AtanPositive_exact : atanP q11EdgeS001G023082P06AtanMagnitude = q11EdgeS001G023082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P06AtanMagnitude q11EdgeS001G023082P06AtanReduced q11EdgeS001G023082P06AtanShifted q11EdgeS001G023082P06AtanPositive
    q11EdgeS001G023082P06AtanReduced_exact q11EdgeS001G023082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06AtanMagnitude = N3.frac (438646039377403233369) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (438646039377403233369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403764733614903233368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P06AtanShifted.lo = N3.frac (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d9413567a1ae62
  have hBridge24 : q11EdgeS001G023082P06AtanShifted.hi = N3.frac (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4e3edda4d9f205d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (159337945277401714548861201381973896191267120012839362810462609735151132601936998079058510599571843060289147383992825656405221093828404342756173383359135660683 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P06AtanShifted.hi) = N3.frac (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (159337945275573921063401144292948671209087050868354007949679662341087332850357523925131077479011063174929676968522185521024844542457484160692958254748109194613 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P06AtanShifted.lo) = N3.frac (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P06AtanPositive.lo = N3.frac (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0793b8c901ad08b
  have hBridge46 : q11EdgeS001G023082P06AtanPositive.hi = N3.frac (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_332733c0766f417e
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P06AtanShifted.hi) = q11EdgeS001G023082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P06AtanShifted.lo) = q11EdgeS001G023082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P06AtanValue_exact : atanI q11EdgeS001G023082P06AtanArgument = q11EdgeS001G023082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P06AtanArgument q11EdgeS001G023082P06AtanMagnitude q11EdgeS001G023082P06AtanPositive q11EdgeS001G023082P06AtanValue
    q11EdgeS001G023082P06AtanMagnitude_exact q11EdgeS001G023082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06AtanArgument = N3.frac (438646039377403233369) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (438646039377403233369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438646039377403233369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P06AtanPositive.lo = N3.frac (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0793b8c901ad08b
  have hBridge10 : q11EdgeS001G023082P06AtanPositive.hi = N3.frac (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_332733c0766f417e
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1639858827775 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30011904446322686085524629765549892005199507277387525483856841880576168897085203480237415185473400304685006602441767324034432460615872411510912810111925606235230503243350016 rfl
  have hInt13 : (57120280212863577376569040227348498683038885235978710443876135556140261771540116235502592454882173136694442958685094780785648067046884631452626586900148265598197399964406241 : Int) * 1099511627776 < ((1639858827775 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8286765666062173793629689687333018075735204661316332553097667126148596520849488811896844894739678333980367601850685506773409440970986687213030962683773593764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P06AtanPositive.lo) = N3.frac (1639858827775) 1099511627776 := root129_rdn_cert (1639858827775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1639858827777 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30044842180682288234626187246489147748926255503792289516988889069210738085956752200031594017605266783132563524697887565481648467337517498152816016478151316699720171663654911 rfl
  have hInt17 : (57120280212898439770816091917773727597115520578827333575457241675687598043070627652185527979370237938131605622906629842088494449317334478424949166018125637913525798027603487 : Int) * 1099511627776 ≤ (1639858827777 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8253827931702571644528132206393762332008456434911568519965619937514027331977940092102666062607811855532810679594565265326193434249341600571127756317547883300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS001G023082P06AtanPositive.hi) = N3.frac (1639858827777) 1099511627776 := root129_rup_cert (1639858827777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P06AtanValue.lo = N3.frac (1639858827775) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082P06AtanValue.hi = N3.frac (1639858827777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639858827775 : Int) * 1099511627776 = (1639858827775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P06AtanPositive.lo) = q11EdgeS001G023082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639858827777 : Int) * 1099511627776 = (1639858827777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P06AtanPositive.hi) = q11EdgeS001G023082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P06 : EV := ⟨⟨((-833792847941 : Rat) / 1099511627776), ((-416896423969 : Rat) / 549755813888)⟩, ⟨((747375689231 : Rat) / 2199023255552), ((747375689233 : Rat) / 2199023255552)⟩, ⟨((1639858827775 : Rat) / 1099511627776), ((1639858827777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082P06AtU_exact : edge q11EdgeS001G023082P06U q11EdgeS001G023082Y = q11EdgeS001G023082P06 := by
  refine q11Edge082_exact q11EdgeS001G023082P06U q11EdgeS001G023082Y q11EdgeS001G023082P06LogArgument q11EdgeS001G023082P06AtanArgument q11EdgeS001G023082P06LogValue q11EdgeS001G023082P06AtanValue q11EdgeS001G023082P06
    q11EdgeS001G023082P06LogArgument_exact q11EdgeS001G023082P06AtanArgument_exact q11EdgeS001G023082P06LogValue_exact q11EdgeS001G023082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P06U = N3.frac (438646039377403233369) (313242445333504405000) := rfl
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
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (438646039377403233369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438646039377403233369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P06LogValue.lo = N3.frac (747375689231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P06LogValue.hi = N3.frac (747375689233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747375689231 : Int) * (2199023255552 : Int) = (747375689231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) = N3.frac (747375689231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747375689233 : Int) * (2199023255552 : Int) = (747375689233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) = N3.frac (747375689233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P06AtanValue.lo = N3.frac (1639858827775) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082P06AtanValue.hi = N3.frac (1639858827777) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747375689231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451647566321 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451647566321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (438646039377403233369 : Int) * (-1451647566321 : Int) * (688827421914352247064032706560000 : Int) = (-636759455538552937760785267765449 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636759455538552937760785267765449) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1639858827775 : Int) * (2152585693482350772075102208 : Int) = (357502607368466265958984375 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.lo) = N3.frac (357502607368466265958984375) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636759455538552937760785267765449 : Int) * 2152585693482350772075102208 + (357502607368466265958984375 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (-522358621180643732653910267765449 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.lo)) = N3.frac (-522358621180643732653910267765449) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747375689233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451647566319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451647566319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (438646039377403233369 : Int) * (-1451647566319 : Int) * (688827421914352247064032706560000 : Int) = (-636759455537675645682030461298711 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636759455537675645682030461298711) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1639858827777 : Int) * (2152585693482350772075102208 : Int) = (357502607368902282281015625 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.hi) = N3.frac (357502607368902282281015625) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636759455537675645682030461298711 : Int) * 2152585693482350772075102208 + (357502607368902282281015625 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (-522358621179626915352105461298711 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.hi)) = N3.frac (-522358621179626915352105461298711) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-833792847941 : Int) * 688827421914352247064032706560000 ≤ (-522358621180643732653910267765449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668012827939243228803901031448576 rfl
  have hInt80 : (-522358621180643732653910267765449 : Int) * 1099511627776 < ((-833792847941 : Int)+1) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20814593975109018260131675111423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.lo))) = N3.frac (-833792847941) 1099511627776 := root129_rdn_cert (-833792847941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-833792847938 : Int)-1) * 688827421914352247064032706560000 < (-522358621179626915352105461298711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408360430768741755539585199243263 rfl
  have hInt84 : (-522358621179626915352105461298711 : Int) * 1099511627776 ≤ (-833792847938 : Int) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280466991145610491524447507316736 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.hi))) = N3.frac (-833792847938) 1099511627776 := root129_rup_cert (-833792847938 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P06.g.lo = N3.frac (-833792847941) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-833792847941 : Int) * 1099511627776 = (-833792847941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.lo))) = q11EdgeS001G023082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P06.g.hi = N3.frac (-416896423969) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-833792847938 : Int) * 549755813888 = (-416896423969 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P06AtanValue.hi))) = q11EdgeS001G023082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P06.l.lo = N3.frac (747375689231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747375689231 : Int) * 2199023255552 = (747375689231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.lo) = q11EdgeS001G023082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P06.l.hi = N3.frac (747375689233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747375689233 : Int) * 2199023255552 = (747375689233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P06LogValue.hi) = q11EdgeS001G023082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P06.a.lo = N3.frac (1639858827775) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1639858827775 : Int) * 1099511627776 = (1639858827775 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082P06AtanValue.lo = q11EdgeS001G023082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P06.a.hi = N3.frac (1639858827777) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1639858827777 : Int) * 1099511627776 = (1639858827777 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082P06AtanValue.hi = q11EdgeS001G023082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P06_exact : edge (q11EdgeS001G023082X - pinnedEdge 6) q11EdgeS001G023082Y = q11EdgeS001G023082P06 := by
  rw [q11EdgeS001G023082P06U_exact]
  exact q11EdgeS001G023082P06AtU_exact

end Li2Lean.P0.Q11Data
end
