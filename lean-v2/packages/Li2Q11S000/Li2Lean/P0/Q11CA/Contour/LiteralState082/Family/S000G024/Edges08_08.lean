/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G024.Coordinates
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
def q11EdgeS000G024082P08U : Rat := ((5779527283360975547471 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082P08LogArgument : Rat := ((33449240337463805765061815648457988174495841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082P08AtanArgument : Rat := ((5779527283360975547471 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082P08U_exact : q11EdgeS000G024082X - pinnedEdge 8 = q11EdgeS000G024082P08U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (40 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (5779527283360975547471 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 8) = N3.frac (5779527283360975547471) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P08U = N3.frac (5779527283360975547471) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5779527283360975547471 : Int) * 5001765973888747645000 = (5779527283360975547471 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 8) = q11EdgeS000G024082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P08LogArgument_exact : q11EdgeS000G024082P08U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P08LogArgument := by
  have hBridge1 : q11EdgeS000G024082P08U = N3.frac (5779527283360975547471) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5779527283360975547471 : Int) * (5779527283360975547471 : Int) * (25017662857551252188479639546493046025000000 : Int) = (33402935619113898139339315648457988174495841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082P08U * q11EdgeS000G024082P08U) = N3.frac (33402935619113898139339315648457988174495841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08U ^ 2) = (q11EdgeS000G024082P08U * q11EdgeS000G024082P08U) := pow_two q11EdgeS000G024082P08U
  have hBridge8 : (q11EdgeS000G024082P08U ^ 2) = N3.frac (33402935619113898139339315648457988174495841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt10 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43037062330000000 : Int) * (43037062330000000 : Int) * (1000706514302050087539185581859721841 : Int) = (1852188733996305028900000000000000 : Int) * 1000353194777749529 * 1000353194777749529 := rfl
  have hBridge14 : (q11EdgeS000G024082Y * q11EdgeS000G024082Y) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G024082Y ^ 2) = (q11EdgeS000G024082Y * q11EdgeS000G024082Y) := pow_two q11EdgeS000G024082Y
  have hBridge16 : (q11EdgeS000G024082Y ^ 2) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := hBridge15.trans hBridge14
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33402935619113898139339315648457988174495841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (33449240337463805765061815648457988174495841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P08U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P08LogArgument = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33449240337463805765061815648457988174495841 : Int) * 25017662857551252188479639546493046025000000 = (33449240337463805765061815648457988174495841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P08U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P08AtanArgument_exact : q11EdgeS000G024082P08U / q11EdgeS000G024082Y = q11EdgeS000G024082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P08U = N3.frac (5779527283360975547471) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5779527283360975547471 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (5779527283360975547471 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P08U / q11EdgeS000G024082Y) = N3.frac (5779527283360975547471) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P08AtanArgument = N3.frac (5779527283360975547471) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5779527283360975547471 : Int) * 215185311650000000000 = (5779527283360975547471 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P08U / q11EdgeS000G024082Y) = q11EdgeS000G024082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P08LogK : Int := 1
def q11EdgeS000G024082P08LogDown : Rat := ((735037259489 : Rat) / 1099511627776)
def q11EdgeS000G024082P08LogUp : Rat := ((367518629745 : Rat) / 549755813888)
def q11EdgeS000G024082P08LogY : Rat := ((-364474368287 : Rat) / 1834548887265)
theorem q11EdgeS000G024082P08LogK_exact : logRed q11EdgeS000G024082P08LogArgument = q11EdgeS000G024082P08LogK := by
  have hBridge1 : q11EdgeS000G024082P08LogArgument = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12126717085405962122718045845461236230934239 : Int) * 33449240337463805765061815648457988174495841 + (16213723744052242939444709642957566961853290 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P08LogArgument.num = (33449240337463805765061815648457988174495841 : Int) ∧ q11EdgeS000G024082P08LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (-12126717085405962122718045845461236230934239) (16213723744052242939444709642957566961853290) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33449240337463805765061815648457988174495841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33449240337463805765061815648457988174495841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33449240337463805765061815648457988174495841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33449240337463805765061815648457988174495841 : Int) * 1 * (25017662857551252188479639546493046025000000 : Int) = (33449240337463805765061815648457988174495841 : Int) * 25017662857551252188479639546493046025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P08LogArgument / pow2z (0 : Int)) = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt41 : (4 : Int) * 25017662857551252188479639546493046025000000 < (33449240337463805765061815648457988174495841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277069582186408541266888759401780423487522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33449240337463805765061815648457988174495841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G024082P08LogDown_exact : rdn (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK) = q11EdgeS000G024082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogArgument = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50035325715102504376959279092986092050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33449240337463805765061815648457988174495841 : Int) * 1 * (50035325715102504376959279092986092050000000 : Int) = (33449240337463805765061815648457988174495841 : Int) * 25017662857551252188479639546493046025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK) = N3.frac (33449240337463805765061815648457988174495841) (50035325715102504376959279092986092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50035325715102504376959279092986092050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735037259489 : Int) * 50035325715102504376959279092986092050000000 ≤ (33449240337463805765061815648457988174495841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47034636266234053440480860066190903602079616 rfl
  have hInt18 : (33449240337463805765061815648457988174495841 : Int) * 1099511627776 < ((735037259489 : Int)+1) * 50035325715102504376959279092986092050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000689448868450936478419026795188447920383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK)) = N3.frac (735037259489) 1099511627776 := root129_rdn_cert (735037259489 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P08LogDown = N3.frac (735037259489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735037259489 : Int) * 1099511627776 = (735037259489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK)) = q11EdgeS000G024082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P08LogUp_exact : rup (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK) = q11EdgeS000G024082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogArgument = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50035325715102504376959279092986092050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33449240337463805765061815648457988174495841 : Int) * 1 * (50035325715102504376959279092986092050000000 : Int) = (33449240337463805765061815648457988174495841 : Int) * 25017662857551252188479639546493046025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK) = N3.frac (33449240337463805765061815648457988174495841) (50035325715102504376959279092986092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50035325715102504376959279092986092050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735037259490 : Int)-1) * 50035325715102504376959279092986092050000000 < (33449240337463805765061815648457988174495841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47034636266234053440480860066190903602079615 rfl
  have hInt18 : (33449240337463805765061815648457988174495841 : Int) * 1099511627776 ≤ (735037259490 : Int) * 50035325715102504376959279092986092050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000689448868450936478419026795188447920384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK)) = N3.frac (735037259490) 1099511627776 := root129_rup_cert (735037259490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P08LogUp = N3.frac (367518629745) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735037259490 : Int) * 549755813888 = (367518629745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P08LogArgument / pow2z q11EdgeS000G024082P08LogK)) = q11EdgeS000G024082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P08LogY_exact : logCoordinate q11EdgeS000G024082P08LogDown = q11EdgeS000G024082P08LogY := by
  have hBridge1 : q11EdgeS000G024082P08LogDown = N3.frac (735037259489) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735037259489 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364474368287 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P08LogDown - (1 : Rat)) = N3.frac (-364474368287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735037259489 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834548887265 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P08LogDown + (1 : Rat)) = N3.frac (1834548887265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364474368287 : Int) * 1099511627776 * (1834548887265 : Int) = (-364474368287 : Int) * 1099511627776 * (1834548887265 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P08LogDown - (1 : Rat)) / (q11EdgeS000G024082P08LogDown + (1 : Rat))) = N3.frac (-364474368287) (1834548887265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P08LogDown = ((q11EdgeS000G024082P08LogDown - (1 : Rat)) / (q11EdgeS000G024082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P08LogDown = N3.frac (-364474368287) (1834548887265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt23 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364474368287 : Int) * 1834548887265 = (-364474368287 : Int) * 1834548887265 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P08LogDown = q11EdgeS000G024082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P08LogH0 : Rat := ((11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956 : Rat) / 11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375)
def q11EdgeS000G024082P08LogH1 : Rat := ((1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549 : Rat) / 3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375)
def q11EdgeS000G024082P08LogH2 : Rat := ((201385055387283401529916548089897142383571848399095499358257894596359880096 : Rat) / 978464800107025884741811992734450212061062853595738644530926602983829859375)
def q11EdgeS000G024082P08LogH3 : Rat := ((42848752647232035737494509921650644790738058018109 : Rat) / 290727844214161387468884968561452340387586130299375)
def q11EdgeS000G024082P08LogH4 : Rat := ((1415438514950430217511548 : Rat) / 12340421939139248823660825)
def q11EdgeS000G024082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P08LogP1 : Rat := ((132841565138207711314369 : Rat) / 3365569619765249679180225)
def q11EdgeS000G024082P08LogP2 : Rat := ((17646881428368682351239341361725960897545868161 : Rat) / 11327058865486807303982531242653987287828031050625)
def q11EdgeS000G024082P08LogP3 : Rat := ((2344239348752866254577392315666629431587326355260660522440186498905409 : Rat) / 38122005198975034470460207509134423846534916373859947189516620895473890625)
def q11EdgeS000G024082P08LogP4 : Rat := ((311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921 : Rat) / 128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625)
def q11EdgeS000G024082P08LogP5 : Rat := ((41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849 : Rat) / 431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625)
def q11EdgeS000G024082P08LogP6 : Rat := ((5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281 : Rat) / 1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625)
theorem q11EdgeS000G024082P08LogH6_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 6 0 = q11EdgeS000G024082P08LogH6 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P08LogH5_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 5 1 = q11EdgeS000G024082P08LogH5 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132841565138207711314369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365569619765249679180225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH6)) = q11EdgeS000G024082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 5 0 q11EdgeS000G024082P08LogH6 q11EdgeS000G024082P08LogH5 q11EdgeS000G024082P08LogH6_exact hBridge32
theorem q11EdgeS000G024082P08LogH4_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 4 2 = q11EdgeS000G024082P08LogH4 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH4 = N3.frac (1415438514950430217511548) (12340421939139248823660825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37021265817417746470982475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132841565138207711314369 : Int) * (1 : Int) * (37021265817417746470982475 : Int) = (132841565138207711314369 : Int) * 3365569619765249679180225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH5) = N3.frac (132841565138207711314369) (37021265817417746470982475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37021265817417746470982475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12340421939139248823660825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37021265817417746470982475 + (132841565138207711314369 : Int) * 9) * (12340421939139248823660825 : Int) = (1415438514950430217511548 : Int) * 9 * 37021265817417746470982475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH5)) = N3.frac (1415438514950430217511548) (12340421939139248823660825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12340421939139248823660825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12340421939139248823660825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415438514950430217511548 : Int) * 12340421939139248823660825 = (1415438514950430217511548 : Int) * 12340421939139248823660825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH5)) = q11EdgeS000G024082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 4 1 q11EdgeS000G024082P08LogH5 q11EdgeS000G024082P08LogH4 q11EdgeS000G024082P08LogH5_exact hBridge32
theorem q11EdgeS000G024082P08LogH3_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 3 3 = q11EdgeS000G024082P08LogH3 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH3 = N3.frac (42848752647232035737494509921650644790738058018109) (290727844214161387468884968561452340387586130299375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P08LogH4 = N3.frac (1415438514950430217511548) (12340421939139248823660825) := rfl
  have hInt19 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12340421939139248823660825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41532549173451626781269281223064620055369447185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132841565138207711314369 : Int) * (1415438514950430217511548 : Int) * (41532549173451626781269281223064620055369447185625 : Int) = (188029067682915565175032671226574962195515833212 : Int) * 3365569619765249679180225 * 12340421939139248823660825 := rfl
  have hBridge23 : ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH4) = N3.frac (188029067682915565175032671226574962195515833212) (41532549173451626781269281223064620055369447185625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41532549173451626781269281223064620055369447185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290727844214161387468884968561452340387586130299375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41532549173451626781269281223064620055369447185625 + (188029067682915565175032671226574962195515833212 : Int) * 7) * (290727844214161387468884968561452340387586130299375 : Int) = (42848752647232035737494509921650644790738058018109 : Int) * 7 * 41532549173451626781269281223064620055369447185625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH4)) = N3.frac (42848752647232035737494509921650644790738058018109) (290727844214161387468884968561452340387586130299375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290727844214161387468884968561452340387586130299375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290727844214161387468884968561452340387586130299375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42848752647232035737494509921650644790738058018109 : Int) * 290727844214161387468884968561452340387586130299375 = (42848752647232035737494509921650644790738058018109 : Int) * 290727844214161387468884968561452340387586130299375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH4)) = q11EdgeS000G024082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 3 2 q11EdgeS000G024082P08LogH4 q11EdgeS000G024082P08LogH3 q11EdgeS000G024082P08LogH4_exact hBridge32
theorem q11EdgeS000G024082P08LogH2_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 2 4 = q11EdgeS000G024082P08LogH2 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH2 = N3.frac (201385055387283401529916548089897142383571848399095499358257894596359880096) (978464800107025884741811992734450212061062853595738644530926602983829859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P08LogH3 = N3.frac (42848752647232035737494509921650644790738058018109) (290727844214161387468884968561452340387586130299375) := rfl
  have hInt19 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290727844214161387468884968561452340387586130299375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132841565138207711314369 : Int) * (42848752647232035737494509921650644790738058018109 : Int) * (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) = (5692095365878224581554149543007099971359277679947770452072573999593908221 : Int) * 3365569619765249679180225 * 290727844214161387468884968561452340387586130299375 := rfl
  have hBridge23 : ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH3) = N3.frac (5692095365878224581554149543007099971359277679947770452072573999593908221) (978464800107025884741811992734450212061062853595738644530926602983829859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 978464800107025884741811992734450212061062853595738644530926602983829859375 + (5692095365878224581554149543007099971359277679947770452072573999593908221 : Int) * 5) * (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) = (201385055387283401529916548089897142383571848399095499358257894596359880096 : Int) * 5 * 978464800107025884741811992734450212061062853595738644530926602983829859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH3)) = N3.frac (201385055387283401529916548089897142383571848399095499358257894596359880096) (978464800107025884741811992734450212061062853595738644530926602983829859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201385055387283401529916548089897142383571848399095499358257894596359880096 : Int) * 978464800107025884741811992734450212061062853595738644530926602983829859375 = (201385055387283401529916548089897142383571848399095499358257894596359880096 : Int) * 978464800107025884741811992734450212061062853595738644530926602983829859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH3)) = q11EdgeS000G024082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 2 3 q11EdgeS000G024082P08LogH3 q11EdgeS000G024082P08LogH2 q11EdgeS000G024082P08LogH3_exact hBridge32
theorem q11EdgeS000G024082P08LogH1_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 1 5 = q11EdgeS000G024082P08LogH1 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH1 = N3.frac (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549) (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P08LogH2 = N3.frac (201385055387283401529916548089897142383571848399095499358257894596359880096) (978464800107025884741811992734450212061062853595738644530926602983829859375) := rfl
  have hInt19 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978464800107025884741811992734450212061062853595738644530926602983829859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132841565138207711314369 : Int) * (201385055387283401529916548089897142383571848399095499358257894596359880096 : Int) * (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) = (26752305953091375755751384478448256871345956212026014644466576237867535372763334266665679401899424 : Int) * 3365569619765249679180225 * 978464800107025884741811992734450212061062853595738644530926602983829859375 := rfl
  have hBridge23 : ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH2) = N3.frac (26752305953091375755751384478448256871345956212026014644466576237867535372763334266665679401899424) (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 + (26752305953091375755751384478448256871345956212026014644466576237867535372763334266665679401899424 : Int) * 3) * (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) = (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549 : Int) * 3 * 3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH2)) = N3.frac (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549) (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549 : Int) * 3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 = (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549 : Int) * 3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH2)) = q11EdgeS000G024082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 1 4 q11EdgeS000G024082P08LogH2 q11EdgeS000G024082P08LogH1 q11EdgeS000G024082P08LogH2_exact hBridge32
theorem q11EdgeS000G024082P08LogH0_exact : hsum (q11EdgeS000G024082P08LogY ^ 2) 0 6 = q11EdgeS000G024082P08LogH0 := by
  have hBridge1 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt2 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge6 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge8 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P08LogH0 = N3.frac (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956) (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P08LogH1 = N3.frac (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549) (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375) := rfl
  have hInt19 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132841565138207711314369 : Int) * (1124449441036386089257312265911636834796946601653039166804198285306444604937451606675030555078852549 : Int) * (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) = (149373623666056333775531484535060465623675498707967809646542414442844305937095451692681674100903489024729500873389135976581 : Int) * 3365569619765249679180225 * 3293091405249884140504682644299565733776801936323039456479195127205731208694064817225094627030859375 := rfl
  have hBridge23 : ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH1) = N3.frac (149373623666056333775531484535060465623675498707967809646542414442844305937095451692681674100903489024729500873389135976581) (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 + (149373623666056333775531484535060465623675498707967809646542414442844305937095451692681674100903489024729500873389135976581 : Int) * 1) * (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) = (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956 : Int) * 1 * 11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH1)) = N3.frac (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956) (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956 : Int) * 11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 = (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956 : Int) * 11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P08LogY ^ 2) * q11EdgeS000G024082P08LogH1)) = q11EdgeS000G024082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 0 5 q11EdgeS000G024082P08LogH1 q11EdgeS000G024082P08LogH0 q11EdgeS000G024082P08LogH1_exact hBridge32
theorem q11EdgeS000G024082P08LogP0_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P08LogP0 := by
  have hBridge1 : q11EdgeS000G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P08LogP1_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P08LogP1 := by
  have hBridge1 : q11EdgeS000G024082P08LogP1 = N3.frac (132841565138207711314369) (3365569619765249679180225) := rfl
  have hBridge2 : q11EdgeS000G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt4 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge8 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge10 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132841565138207711314369 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1 * 3365569619765249679180225 := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogP0 * (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132841565138207711314369 : Int) * 3365569619765249679180225 = (132841565138207711314369 : Int) * 3365569619765249679180225 := rfl
  have hBridge19 : (q11EdgeS000G024082P08LogP0 * (q11EdgeS000G024082P08LogY ^ 2)) = q11EdgeS000G024082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 0 q11EdgeS000G024082P08LogP0 q11EdgeS000G024082P08LogP1 q11EdgeS000G024082P08LogP0_exact hBridge19
theorem q11EdgeS000G024082P08LogP2_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P08LogP2 := by
  have hBridge1 : q11EdgeS000G024082P08LogP2 = N3.frac (17646881428368682351239341361725960897545868161) (11327058865486807303982531242653987287828031050625) := rfl
  have hBridge2 : q11EdgeS000G024082P08LogP1 = N3.frac (132841565138207711314369) (3365569619765249679180225) := rfl
  have hBridge3 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt4 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge8 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge10 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge9.trans hBridge8
  have hInt11 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11327058865486807303982531242653987287828031050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132841565138207711314369 : Int) * (132841565138207711314369 : Int) * (11327058865486807303982531242653987287828031050625 : Int) = (17646881428368682351239341361725960897545868161 : Int) * 3365569619765249679180225 * 3365569619765249679180225 := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogP1 * (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (17646881428368682351239341361725960897545868161) (11327058865486807303982531242653987287828031050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11327058865486807303982531242653987287828031050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11327058865486807303982531242653987287828031050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17646881428368682351239341361725960897545868161 : Int) * 11327058865486807303982531242653987287828031050625 = (17646881428368682351239341361725960897545868161 : Int) * 11327058865486807303982531242653987287828031050625 := rfl
  have hBridge19 : (q11EdgeS000G024082P08LogP1 * (q11EdgeS000G024082P08LogY ^ 2)) = q11EdgeS000G024082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 1 q11EdgeS000G024082P08LogP1 q11EdgeS000G024082P08LogP2 q11EdgeS000G024082P08LogP1_exact hBridge19
theorem q11EdgeS000G024082P08LogP3_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P08LogP3 := by
  have hBridge1 : q11EdgeS000G024082P08LogP3 = N3.frac (2344239348752866254577392315666629431587326355260660522440186498905409) (38122005198975034470460207509134423846534916373859947189516620895473890625) := rfl
  have hBridge2 : q11EdgeS000G024082P08LogP2 = N3.frac (17646881428368682351239341361725960897545868161) (11327058865486807303982531242653987287828031050625) := rfl
  have hBridge3 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt4 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge8 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge10 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge9.trans hBridge8
  have hInt11 : (11327058865486807303982531242653987287828031050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38122005198975034470460207509134423846534916373859947189516620895473890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17646881428368682351239341361725960897545868161 : Int) * (132841565138207711314369 : Int) * (38122005198975034470460207509134423846534916373859947189516620895473890625 : Int) = (2344239348752866254577392315666629431587326355260660522440186498905409 : Int) * 11327058865486807303982531242653987287828031050625 * 3365569619765249679180225 := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogP2 * (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (2344239348752866254577392315666629431587326355260660522440186498905409) (38122005198975034470460207509134423846534916373859947189516620895473890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38122005198975034470460207509134423846534916373859947189516620895473890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38122005198975034470460207509134423846534916373859947189516620895473890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2344239348752866254577392315666629431587326355260660522440186498905409 : Int) * 38122005198975034470460207509134423846534916373859947189516620895473890625 = (2344239348752866254577392315666629431587326355260660522440186498905409 : Int) * 38122005198975034470460207509134423846534916373859947189516620895473890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P08LogP2 * (q11EdgeS000G024082P08LogY ^ 2)) = q11EdgeS000G024082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 2 q11EdgeS000G024082P08LogP2 q11EdgeS000G024082P08LogP3 q11EdgeS000G024082P08LogP2_exact hBridge19
theorem q11EdgeS000G024082P08LogP4_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P08LogP4 := by
  have hBridge1 : q11EdgeS000G024082P08LogP4 = N3.frac (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921) (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625) := rfl
  have hBridge2 : q11EdgeS000G024082P08LogP3 = N3.frac (2344239348752866254577392315666629431587326355260660522440186498905409) (38122005198975034470460207509134423846534916373859947189516620895473890625) := rfl
  have hBridge3 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt4 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge8 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge10 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge9.trans hBridge8
  have hInt11 : (38122005198975034470460207509134423846534916373859947189516620895473890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2344239348752866254577392315666629431587326355260660522440186498905409 : Int) * (132841565138207711314369 : Int) * (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 : Int) = (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921 : Int) * 38122005198975034470460207509134423846534916373859947189516620895473890625 * 3365569619765249679180225 := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogP3 * (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921) (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921 : Int) * 128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 = (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921 : Int) * 128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P08LogP3 * (q11EdgeS000G024082P08LogY ^ 2)) = q11EdgeS000G024082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 3 q11EdgeS000G024082P08LogP3 q11EdgeS000G024082P08LogP4 q11EdgeS000G024082P08LogP3_exact hBridge19
theorem q11EdgeS000G024082P08LogP5_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P08LogP5 := by
  have hBridge1 : q11EdgeS000G024082P08LogP5 = N3.frac (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849) (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625) := rfl
  have hBridge2 : q11EdgeS000G024082P08LogP4 = N3.frac (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921) (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625) := rfl
  have hBridge3 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt4 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge8 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge10 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge9.trans hBridge8
  have hInt11 : (128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311412424146903506657969738394503547849635404907290226683896891537926216730904572883193521921 : Int) * (132841565138207711314369 : Int) * (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 : Int) = (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849 : Int) * 128302262542203278201481141985697366251044231285313225577111498462560956182885642229549141312890625 * 3365569619765249679180225 := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogP4 * (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849) (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849 : Int) * 431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 = (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849 : Int) * 431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P08LogP4 * (q11EdgeS000G024082P08LogY ^ 2)) = q11EdgeS000G024082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 4 q11EdgeS000G024082P08LogP4 q11EdgeS000G024082P08LogP5 q11EdgeS000G024082P08LogP4_exact hBridge19
theorem q11EdgeS000G024082P08LogP6_exact : (q11EdgeS000G024082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P08LogP6 := by
  have hBridge1 : q11EdgeS000G024082P08LogP6 = N3.frac (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281) (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625) := rfl
  have hBridge2 : q11EdgeS000G024082P08LogP5 = N3.frac (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849) (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625) := rfl
  have hBridge3 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hInt4 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge8 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge10 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge9.trans hBridge8
  have hInt11 : (431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41368513827158050144635693530675604629730390886311880952630405418485806696924581324614540454944033072446397123782849 : Int) * (132841565138207711314369 : Int) * (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 : Int) = (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281 : Int) * 431810196959184323685627950131588115425800662768188852139702350871895103090028810286375365408134350145157558336475087890625 * 3365569619765249679180225 := rfl
  have hBridge15 : (q11EdgeS000G024082P08LogP5 * (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281) (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281 : Int) * 1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 = (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281 : Int) * 1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P08LogP5 * (q11EdgeS000G024082P08LogY ^ 2)) = q11EdgeS000G024082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08LogY ^ 2) 5 q11EdgeS000G024082P08LogP5 q11EdgeS000G024082P08LogP6 q11EdgeS000G024082P08LogP5_exact hBridge19
def q11EdgeS000G024082P08LogPositive : QI := ⟨((319349837011 : Rat) / 1099511627776), ((159674920227 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P08LogPositive_exact : logPos q11EdgeS000G024082P08LogArgument q11EdgeS000G024082P08LogK = q11EdgeS000G024082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P08LogArgument q11EdgeS000G024082P08LogK q11EdgeS000G024082P08LogDown q11EdgeS000G024082P08LogUp q11EdgeS000G024082P08LogY q11EdgeS000G024082P08LogH0 q11EdgeS000G024082P08LogP6 q11EdgeS000G024082P08LogPositive
    q11EdgeS000G024082P08LogDown_exact q11EdgeS000G024082P08LogUp_exact q11EdgeS000G024082P08LogY_exact q11EdgeS000G024082P08LogH0_exact q11EdgeS000G024082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08LogDown = N3.frac (735037259489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P08LogUp = N3.frac (367518629745) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082P08LogY = N3.frac (-364474368287) (1834548887265) := rfl
  have hBridge7 : q11EdgeS000G024082P08LogH0 = N3.frac (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956) (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375) := rfl
  have hBridge8 : q11EdgeS000G024082P08LogP6 = N3.frac (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281) (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735037259489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735037259488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834548887265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834548887264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364474368287 : Int) * 1 < (0 : Int) * 1834548887265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364474368286 rfl
  have hBridge16 : q11EdgeS000G024082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082P08LogY) = N3.frac (364474368287) (1834548887265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364474368287) (1834548887265))
  have hInt18 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364474368287 : Int) * (11232502012285120641706648871245822094885892509758148347898902753488151951914501582376316052909685142750440164842916391835956 : Int) * (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) = (-4093959075210075659215614912915042606721522645842286102251285284818039068413103964471069685694514760668036096772314098501167427232727372 : Int) * 1834548887265 * 11083128388619064307931117386710761629262217011050180538252360339045307645977406130683634378808781653725710663969527255859375 := rfl
  have hBridge22 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0) = N3.frac (-4093959075210075659215614912915042606721522645842286102251285284818039068413103964471069685694514760668036096772314098501167427232727372) (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4093959075210075659215614912915042606721522645842286102251285284818039068413103964471069685694514760668036096772314098501167427232727372 : Int) * (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) = (-8187918150420151318431229825830085213443045291684572204502570569636078136826207928942139371389029521336072193544628197002334854465454744 : Int) * 1 * 20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) = N3.frac (-8187918150420151318431229825830085213443045291684572204502570569636078136826207928942139371389029521336072193544628197002334854465454744) (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2666126563117099236701974341557031408527636109421515077972628176656502319247526765605345391888083481214135626112160566091314130835767478899565334753629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364474368287 : Int) * (5495458124241262500090223952518490024025792592360406367217253473482661956995330420705950265804384640787999684866226830945597638755129457281 : Int) * (2666126563117099236701974341557031408527636109421515077972628176656502319247526765605345391888083481214135626112160566091314130835767478899565334753629150390625 : Int) = (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * 1834548887265 * 1453287280390679557507177108449347893986408069764955214019824070756010842951814939681743369574441593104795033973597173531364650872863791074462890625 := rfl
  have hBridge32 : ((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) = N3.frac (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647) (2666126563117099236701974341557031408527636109421515077972628176656502319247526765605345391888083481214135626112160566091314130835767478899565334753629150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834548887265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364474368287 : Int) * (-364474368287 : Int) * (3365569619765249679180225 : Int) = (132841565138207711314369 : Int) * 1834548887265 * 1834548887265 := rfl
  have hBridge37 : (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) = N3.frac (132841565138207711314369) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082P08LogY ^ 2) = (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogY) := pow_two q11EdgeS000G024082P08LogY
  have hBridge39 : (q11EdgeS000G024082P08LogY ^ 2) = N3.frac (132841565138207711314369) (3365569619765249679180225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365569619765249679180225 - (132841565138207711314369 : Int) * 1) * (3365569619765249679180225 : Int) = (3232728054627041967865856 : Int) * 1 * 3365569619765249679180225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2)) = N3.frac (3232728054627041967865856) (3365569619765249679180225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2666126563117099236701974341557031408527636109421515077972628176656502319247526765605345391888083481214135626112160566091314130835767478899565334753629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365569619765249679180225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2560892541683981560913340970479525960630882140117119428232499768710784062382583733153171395208020069810459047319926256020317165103831052683993048678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232728054627041967865856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * 3365569619765249679180225 * (2560892541683981560913340970479525960630882140117119428232499768710784062382583733153171395208020069810459047319926256020317165103831052683993048678400000000000 : Int) = (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * 2666126563117099236701974341557031408527636109421515077972628176656502319247526765605345391888083481214135626112160566091314130835767478899565334753629150390625 * (3232728054627041967865856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))) = N3.frac (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647) (2560892541683981560913340970479525960630882140117119428232499768710784062382583733153171395208020069810459047319926256020317165103831052683993048678400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2560892541683981560913340970479525960630882140117119428232499768710784062382583733153171395208020069810459047319926256020317165103831052683993048678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * (1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 : Int) = (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * 1 * 2560892541683981560913340970479525960630882140117119428232499768710784062382583733153171395208020069810459047319926256020317165103831052683993048678400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2)))) = N3.frac (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647) (1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G024082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G024082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G024082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367518629745 : Int) * 1099511627776 - (735037259489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G024082P08LogUp - q11EdgeS000G024082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735037259489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735037259489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735037259489 : Int) = (1 : Int) * 1099511627776 * (735037259489 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082P08LogUp - q11EdgeS000G024082P08LogDown) / q11EdgeS000G024082P08LogDown) = N3.frac (1) (735037259489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19718872570966658019032725472692349896857792478901819597390248219073037280345894745279419743101754537540534664363432171356442171299499105666746474823680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8187918150420151318431229825830085213443045291684572204502570569636078136826207928942139371389029521336072193544628197002334854465454744 : Int) * 1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 - (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * 20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375) * (19718872570966658019032725472692349896857792478901819597390248219073037280345894745279419743101754537540534664363432171356442171299499105666746474823680000000000 : Int) = (-7940793845001440884654160771319611261486526811899309711270568274496353116064193992360572056759354305131836908858191423583110037879738650936857215552908135020023 : Int) * 20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 * 1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) = N3.frac (-7940793845001440884654160771319611261486526811899309711270568274496353116064193992360572056759354305131836908858191423583110037879738650936857215552908135020023) (19718872570966658019032725472692349896857792478901819597390248219073037280345894745279419743101754537540534664363432171356442171299499105666746474823680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19718872570966658019032725472692349896857792478901819597390248219073037280345894745279419743101754537540534664363432171356442171299499105666746474823680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7940793845001440884654160771319611261486526811899309711270568274496353116064193992360572056759354305131836908858191423583110037879738650936857215552908135020023 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19718872570966658019032725472692349896857792478901819597390248219073037280345894745279419743101754537540534664363432171356442171299499105666746474823680000000000) * (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 : Int) = (279652689520748935467142521144968838718226482076248080330833616058551845389146359168551477350544452821773409437318677047386762623040100867828880221960341168711743072197 : Int) * 19718872570966658019032725472692349896857792478901819597390248219073037280345894745279419743101754537540534664363432171356442171299499105666746474823680000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogK : Rat) * L2.lo)) = N3.frac (279652689520748935467142521144968838718226482076248080330833616058551845389146359168551477350544452821773409437318677047386762623040100867828880221960341168711743072197) (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8187918150420151318431229825830085213443045291684572204502570569636078136826207928942139371389029521336072193544628197002334854465454744 : Int) * 1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 + (2002953628280496110899726655598532934193912207695043212922121005834749722623040215695635167711092829865971599031973098310146642248954638023397627647647 : Int) * 20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375) * (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 : Int) = (-39703968916552345668074402778040151345258562193634068571316186582475130681769512677854667066668955698150888744931330866991693049636110348345271822161306017362477 : Int) * 20332540852756236916080508716058322445363658680529062915528226427755387274347446970376650623389749879052849040106640555104905357568359375 * 1280446270841990780456670485239762980315441070058559714116249884355392031191291866576585697604010034905229523659963128010158582551915526341996524339200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) = N3.frac (-39703968916552345668074402778040151345258562193634068571316186582475130681769512677854667066668955698150888744931330866991693049636110348345271822161306017362477) (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735037259489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39703968916552345668074402778040151345258562193634068571316186582475130681769512677854667066668955698150888744931330866991693049636110348345271822161306017362477 : Int) * 735037259489 + (1 : Int) * 98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000) * (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 : Int) = (-39703968916418210477535386602913735450569005542219346532235566288536360542010778912686840842829423673478412090760985483952384740843888364048417361335706017362477 : Int) * 98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 * 735037259489 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogUp - q11EdgeS000G024082P08LogDown) / q11EdgeS000G024082P08LogDown)) = N3.frac (-39703968916418210477535386602913735450569005542219346532235566288536360542010778912686840842829423673478412090760985483952384740843888364048417361335706017362477) (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39703968916418210477535386602913735450569005542219346532235566288536360542010778912686840842829423673478412090760985483952384740843888364048417361335706017362477 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000) * (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 : Int) = (279652692534313329469427790837734015934620936613754562494911389948590069376423139346397030352195598582585612095965946643586646625741488089436799433731162977949748271163 : Int) * 98594362854833290095163627363461749484288962394509097986951241095365186401729473726397098715508772687702673321817160856782210856497495528333732374118400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogUp - q11EdgeS000G024082P08LogDown) / q11EdgeS000G024082P08LogDown)) + ((q11EdgeS000G024082P08LogK : Rat) * L2.hi)) = N3.frac (279652692534313329469427790837734015934620936613754562494911389948590069376423139346397030352195598582585612095965946643586646625741488089436799433731162977949748271163) (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319349837011 : Int) * 962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 ≤ (279652689520748935467142521144968838718226482076248080330833616058551845389146359168551477350544452821773409437318677047386762623040100867828880221960341168711743072197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738711808704619986150814528938129837243537573522860523985922137039257174708208420479109740523744296638404329928364259604772848403133748792771950750554866237614558543872 rfl
  have hInt115 : (279652689520748935467142521144968838718226482076248080330833616058551845389146359168551477350544452821773409437318677047386762623040100867828880221960341168711743072197 : Int) * 1099511627776 < ((319349837011 : Int)+1) * 962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224123766049611362434767769533176310063971824861017386042898576782668473746180971380236926619896061639942089230006451887240929492349605976112154465445133762385441456127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogK : Rat) * L2.lo))) = N3.frac (319349837011) 1099511627776 := root129_rdn_cert (319349837011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319349840454 : Int)-1) * 962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 < (279652692534313329469427790837734015934620936613754562494911389948590069376423139346397030352195598582585612095965946643586646625741488089436799433731162977949748271163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107755761888006498375942602429346107029569784591758488483424449081956881491016394176215523279697999623283862752023987765933977432835926880120944215075316755871970623487 rfl
  have hInt119 : (279652692534313329469427790837734015934620936613754562494911389948590069376423139346397030352195598582585612095965946643586646625741488089436799433731162977949748271163 : Int) * 1099511627776 ≤ (319349840454 : Int) * 962835574754231348585582298471306147307509398383877910028820713821925648454389391859346667143640358278346419158370711492013777895483354768884105216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 855079812866224850209639696041960040277939613792119421545396264739968766963372997683131143863942358655062556406346723726079800462647427888763161000924683244128029376512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogUp - q11EdgeS000G024082P08LogDown) / q11EdgeS000G024082P08LogDown)) + ((q11EdgeS000G024082P08LogK : Rat) * L2.hi))) = N3.frac (319349840454) 1099511627776 := root129_rup_cert (319349840454 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082P08LogPositive.lo = N3.frac (319349837011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G024082P08LogPositive.hi = N3.frac (159674920227) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319349837011 : Int) * 1099511627776 = (319349837011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogK : Rat) * L2.lo))) = q11EdgeS000G024082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319349840454 : Int) * 549755813888 = (159674920227 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082P08LogY * q11EdgeS000G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P08LogY) * q11EdgeS000G024082P08LogP6) / ((1 : Rat) - (q11EdgeS000G024082P08LogY ^ 2))))) + ((q11EdgeS000G024082P08LogUp - q11EdgeS000G024082P08LogDown) / q11EdgeS000G024082P08LogDown)) + ((q11EdgeS000G024082P08LogK : Rat) * L2.hi))) = q11EdgeS000G024082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082P08LogValue : QI := ⟨((319349837011 : Rat) / 1099511627776), ((159674920227 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P08LogValue_exact : logI q11EdgeS000G024082P08LogArgument = q11EdgeS000G024082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P08LogArgument q11EdgeS000G024082P08LogK q11EdgeS000G024082P08LogPositive q11EdgeS000G024082P08LogValue q11EdgeS000G024082P08LogK_exact q11EdgeS000G024082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08LogArgument = N3.frac (33449240337463805765061815648457988174495841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (33449240337463805765061815648457988174495841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33449240337463805765061815648457988174495840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P08LogPositive.lo = N3.frac (319349837011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G024082P08LogPositive.hi = N3.frac (159674920227) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082P08LogValue.lo = N3.frac (319349837011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G024082P08LogValue.hi = N3.frac (159674920227) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319349837011 : Int) * 1099511627776 = (319349837011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G024082P08LogPositive.lo = q11EdgeS000G024082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159674920227 : Int) * 549755813888 = (159674920227 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082P08LogPositive.hi = q11EdgeS000G024082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P08AtanMagnitude : Rat := ((5779527283360975547471 : Rat) / 215185311650000000000)
def q11EdgeS000G024082P08AtanReduced : Rat := ((215185311650000000000 : Rat) / 5779527283360975547471)
def q11EdgeS000G024082P08AtanRatio : Rat := ((215185311650000000000 : Rat) / 5779527283360975547471)
def q11EdgeS000G024082P08AtanDown : Rat := ((40937388247 : Rat) / 1099511627776)
def q11EdgeS000G024082P08AtanUp : Rat := ((5117173531 : Rat) / 137438953472)
def q11EdgeS000G024082P08AtanIndex : Nat := 0
theorem q11EdgeS000G024082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P08AtanArgument = q11EdgeS000G024082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P08AtanArgument = N3.frac (5779527283360975547471) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (5779527283360975547471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779527283360975547471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P08AtanMagnitude = N3.frac (5779527283360975547471) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5779527283360975547471 : Int) * 215185311650000000000 = (5779527283360975547471 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P08AtanArgument = q11EdgeS000G024082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P08AtanMagnitude = q11EdgeS000G024082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P08AtanMagnitude = N3.frac (5779527283360975547471) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (5779527283360975547471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5564341971710975547470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (5779527283360975547471 : Int) = (215185311650000000000 : Int) * 1 * (5779527283360975547471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P08AtanMagnitude) = N3.frac (215185311650000000000) (5779527283360975547471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P08AtanReduced = N3.frac (215185311650000000000) (5779527283360975547471) := rfl
  have hInt14 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 5779527283360975547471 = (215185311650000000000 : Int) * 5779527283360975547471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P08AtanMagnitude) = q11EdgeS000G024082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P08AtanIndex_exact : atIdx q11EdgeS000G024082P08AtanReduced = q11EdgeS000G024082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P08AtanReduced = N3.frac (215185311650000000000) (5779527283360975547471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5779527283360975547471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5779527283360975547470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 5779527283360975547471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4058044790160975547470 rfl
  have hBridge13 : q11EdgeS000G024082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P08AtanIndex]
theorem q11EdgeS000G024082P08AtanRatio_exact : (q11EdgeS000G024082P08AtanReduced - (q11EdgeS000G024082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P08AtanReduced * ((q11EdgeS000G024082P08AtanIndex : Rat) / 4)) = q11EdgeS000G024082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P08AtanReduced = N3.frac (215185311650000000000) (5779527283360975547471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 5779527283360975547471) * (5779527283360975547471 : Int) = (215185311650000000000 : Int) * 5779527283360975547471 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P08AtanReduced - ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (5779527283360975547471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5779527283360975547471 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P08AtanReduced * ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P08AtanReduced * ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (5779527283360975547471 : Int) = (215185311650000000000 : Int) * 5779527283360975547471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P08AtanReduced - ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P08AtanReduced * ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (5779527283360975547471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P08AtanRatio = N3.frac (215185311650000000000) (5779527283360975547471) := rfl
  have hInt35 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5779527283360975547471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 5779527283360975547471 = (215185311650000000000 : Int) * 5779527283360975547471 := rfl
  have hBridge38 : ((q11EdgeS000G024082P08AtanReduced - ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P08AtanReduced * ((q11EdgeS000G024082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P08AtanDown_exact : rdn q11EdgeS000G024082P08AtanRatio = q11EdgeS000G024082P08AtanDown := by
  have hBridge1 : q11EdgeS000G024082P08AtanRatio = N3.frac (215185311650000000000) (5779527283360975547471) := rfl
  have hInt2 : 0 < (5779527283360975547471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40937388247 : Int) * 5779527283360975547471 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2699917354906294026663 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((40937388247 : Int)+1) * 5779527283360975547471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3079609928454681520807 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P08AtanRatio) = N3.frac (40937388247) 1099511627776 := root129_rdn_cert (40937388247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40937388247 : Int) * 1099511627776 = (40937388247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P08AtanRatio) = q11EdgeS000G024082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P08AtanUp_exact : rup q11EdgeS000G024082P08AtanRatio = q11EdgeS000G024082P08AtanUp := by
  have hBridge1 : q11EdgeS000G024082P08AtanRatio = N3.frac (215185311650000000000) (5779527283360975547471) := rfl
  have hInt2 : 0 < (5779527283360975547471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40937388248 : Int)-1) * 5779527283360975547471 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2699917354906294026662 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (40937388248 : Int) * 5779527283360975547471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3079609928454681520808 rfl
  have hBridge5 : (rup q11EdgeS000G024082P08AtanRatio) = N3.frac (40937388248) 1099511627776 := root129_rup_cert (40937388248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P08AtanUp = N3.frac (5117173531) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40937388248 : Int) * 137438953472 = (5117173531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P08AtanRatio) = q11EdgeS000G024082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P08AtanH0 : Rat := ((1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G024082P08AtanH1 : Rat := ((352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G024082P08AtanH2 : Rat := ((174744846405833205037467505892979645369787135123754028653642959710967058659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G024082P08AtanH3 : Rat := ((144532836862886794252260550939850963578383774985759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G024082P08AtanH4 : Rat := ((13283101187952550398170855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P08AtanP1 : Rat := ((1675869756485613733009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P08AtanP2 : Rat := ((2808539440703150272731904649294936336194081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P08AtanP3 : Rat := ((4706746308571430238097416301796807207171865488174441113940119729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P08AtanP4 : Rat := ((7887893789985164146923041813771345675975634567803926752206001142772725974092099434561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P08AtanP5 : Rat := ((13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P08AtanP6 : Rat := ((22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P08AtanH6_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 6 0 = q11EdgeS000G024082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P08AtanH5_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 5 1 = q11EdgeS000G024082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1675869756485613733009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH6)) = q11EdgeS000G024082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P08AtanDown ^ 2) 5 0 q11EdgeS000G024082P08AtanH6 q11EdgeS000G024082P08AtanH5 q11EdgeS000G024082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21e0f5b3f839b1fd : q11EdgeS000G024082P08AtanH4 = N3.frac (13283101187952550398170855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanH4_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 4 2 = q11EdgeS000G024082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH4 = N3.frac (13283101187952550398170855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21e0f5b3f839b1fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1675869756485613733009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1675869756485613733009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH5) = N3.frac (-1675869756485613733009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1675869756485613733009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283101187952550398170855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH5)) = N3.frac (13283101187952550398170855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283101187952550398170855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283101187952550398170855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH5)) = q11EdgeS000G024082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P08AtanDown ^ 2) 4 1 q11EdgeS000G024082P08AtanH5 q11EdgeS000G024082P08AtanH4 q11EdgeS000G024082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_82eb123a80b171fb : q11EdgeS000G024082P08AtanH3 = N3.frac (144532836862886794252260550939850963578383774985759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanH3_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 3 3 = q11EdgeS000G024082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH3 = N3.frac (144532836862886794252260550939850963578383774985759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82eb123a80b171fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P08AtanH4 = N3.frac (13283101187952550398170855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21e0f5b3f839b1fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1675869756485613733009 : Int) * (13283101187952550398170855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-22260747553227807129178214151579338221935252695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH4) = N3.frac (-22260747553227807129178214151579338221935252695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-22260747553227807129178214151579338221935252695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144532836862886794252260550939850963578383774985759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH4)) = N3.frac (144532836862886794252260550939850963578383774985759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144532836862886794252260550939850963578383774985759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144532836862886794252260550939850963578383774985759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH4)) = q11EdgeS000G024082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P08AtanDown ^ 2) 3 2 q11EdgeS000G024082P08AtanH4 q11EdgeS000G024082P08AtanH3 q11EdgeS000G024082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db2f8f46c6ff2696 : q11EdgeS000G024082P08AtanH2 = N3.frac (174744846405833205037467505892979645369787135123754028653642959710967058659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanH2_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 2 4 = q11EdgeS000G024082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH2 = N3.frac (174744846405833205037467505892979645369787135123754028653642959710967058659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db2f8f46c6ff2696
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P08AtanH3 = N3.frac (144532836862886794252260550939850963578383774985759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82eb123a80b171fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1675869756485613733009 : Int) * (144532836862886794252260550939850963578383774985759 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-34602601445368718255789336113857539426754133386449640079210843400459833 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH3) = N3.frac (-34602601445368718255789336113857539426754133386449640079210843400459833) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-34602601445368718255789336113857539426754133386449640079210843400459833 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174744846405833205037467505892979645369787135123754028653642959710967058659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH3)) = N3.frac (174744846405833205037467505892979645369787135123754028653642959710967058659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174744846405833205037467505892979645369787135123754028653642959710967058659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174744846405833205037467505892979645369787135123754028653642959710967058659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH3)) = q11EdgeS000G024082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P08AtanDown ^ 2) 2 3 q11EdgeS000G024082P08AtanH3 q11EdgeS000G024082P08AtanH2 q11EdgeS000G024082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e418541042db2491 : q11EdgeS000G024082P08AtanH1 = N3.frac (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanH1_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 1 5 = q11EdgeS000G024082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH1 = N3.frac (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e418541042db2491
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P08AtanH2 = N3.frac (174744846405833205037467505892979645369787135123754028653642959710967058659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db2f8f46c6ff2696
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1675869756485613733009 : Int) * (174744846405833205037467505892979645369787135123754028653642959710967058659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-292849603193259667490059639250047859647058247545860006714947330446334503091190118236825667574931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH2) = N3.frac (-292849603193259667490059639250047859647058247545860006714947330446334503091190118236825667574931) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-292849603193259667490059639250047859647058247545860006714947330446334503091190118236825667574931 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH2)) = N3.frac (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH2)) = q11EdgeS000G024082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P08AtanDown ^ 2) 1 4 q11EdgeS000G024082P08AtanH2 q11EdgeS000G024082P08AtanH1 q11EdgeS000G024082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9b68af94be320a9 : q11EdgeS000G024082P08AtanH0 = N3.frac (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanH0_exact : hsum (-q11EdgeS000G024082P08AtanDown ^ 2) 0 6 = q11EdgeS000G024082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge8 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (-1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P08AtanH0 = N3.frac (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9b68af94be320a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P08AtanH1 = N3.frac (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e418541042db2491
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1675869756485613733009 : Int) * (352145011323756903927688521878726051049799187941301847034546917960219920250714500635551918676960109 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-590149174374768173098036971607662286069800036575737755728127834482258800874522432241317982731606650941314390891669537981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH1) = N3.frac (-590149174374768173098036971607662286069800036575737755728127834482258800874522432241317982731606650941314390891669537981) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-590149174374768173098036971607662286069800036575737755728127834482258800874522432241317982731606650941314390891669537981 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH1)) = N3.frac (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P08AtanDown ^ 2)) * q11EdgeS000G024082P08AtanH1)) = q11EdgeS000G024082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P08AtanDown ^ 2) 0 5 q11EdgeS000G024082P08AtanH1 q11EdgeS000G024082P08AtanH0 q11EdgeS000G024082P08AtanH1_exact hBridge33
theorem q11EdgeS000G024082P08AtanP0_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67160b441cfbc90f : q11EdgeS000G024082P08AtanP1 = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanP1_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP1 = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67160b441cfbc90f
  have hBridge2 : q11EdgeS000G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge10 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1675869756485613733009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08AtanP0 * (q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1675869756485613733009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1675869756485613733009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P08AtanP0 * (q11EdgeS000G024082P08AtanDown ^ 2)) = q11EdgeS000G024082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08AtanDown ^ 2) 0 q11EdgeS000G024082P08AtanP0 q11EdgeS000G024082P08AtanP1 q11EdgeS000G024082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea0c7c5de633651b : q11EdgeS000G024082P08AtanP2 = N3.frac (2808539440703150272731904649294936336194081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanP2_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP2 = N3.frac (2808539440703150272731904649294936336194081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea0c7c5de633651b
  have hBridge2 : q11EdgeS000G024082P08AtanP1 = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67160b441cfbc90f
  have hBridge3 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge10 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1675869756485613733009 : Int) * (1675869756485613733009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2808539440703150272731904649294936336194081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08AtanP1 * (q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (2808539440703150272731904649294936336194081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2808539440703150272731904649294936336194081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2808539440703150272731904649294936336194081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P08AtanP1 * (q11EdgeS000G024082P08AtanDown ^ 2)) = q11EdgeS000G024082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08AtanDown ^ 2) 1 q11EdgeS000G024082P08AtanP1 q11EdgeS000G024082P08AtanP2 q11EdgeS000G024082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f60b217cc53abfac : q11EdgeS000G024082P08AtanP3 = N3.frac (4706746308571430238097416301796807207171865488174441113940119729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanP3_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP3 = N3.frac (4706746308571430238097416301796807207171865488174441113940119729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f60b217cc53abfac
  have hBridge2 : q11EdgeS000G024082P08AtanP2 = N3.frac (2808539440703150272731904649294936336194081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea0c7c5de633651b
  have hBridge3 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge10 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2808539440703150272731904649294936336194081 : Int) * (1675869756485613733009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4706746308571430238097416301796807207171865488174441113940119729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08AtanP2 * (q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (4706746308571430238097416301796807207171865488174441113940119729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4706746308571430238097416301796807207171865488174441113940119729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4706746308571430238097416301796807207171865488174441113940119729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P08AtanP2 * (q11EdgeS000G024082P08AtanDown ^ 2)) = q11EdgeS000G024082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08AtanDown ^ 2) 2 q11EdgeS000G024082P08AtanP2 q11EdgeS000G024082P08AtanP3 q11EdgeS000G024082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb3dc4601c3292d8 : q11EdgeS000G024082P08AtanP4 = N3.frac (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanP4_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP4 = N3.frac (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb3dc4601c3292d8
  have hBridge2 : q11EdgeS000G024082P08AtanP3 = N3.frac (4706746308571430238097416301796807207171865488174441113940119729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f60b217cc53abfac
  have hBridge3 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge10 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4706746308571430238097416301796807207171865488174441113940119729 : Int) * (1675869756485613733009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08AtanP3 * (q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P08AtanP3 * (q11EdgeS000G024082P08AtanDown ^ 2)) = q11EdgeS000G024082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08AtanDown ^ 2) 3 q11EdgeS000G024082P08AtanP3 q11EdgeS000G024082P08AtanP4 q11EdgeS000G024082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_abdecbfcdb11ecdd : q11EdgeS000G024082P08AtanP5 = N3.frac (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanP5_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP5 = N3.frac (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_abdecbfcdb11ecdd
  have hBridge2 : q11EdgeS000G024082P08AtanP4 = N3.frac (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb3dc4601c3292d8
  have hBridge3 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge10 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7887893789985164146923041813771345675975634567803926752206001142772725974092099434561 : Int) * (1675869756485613733009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08AtanP4 * (q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P08AtanP4 * (q11EdgeS000G024082P08AtanDown ^ 2)) = q11EdgeS000G024082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08AtanDown ^ 2) 4 q11EdgeS000G024082P08AtanP4 q11EdgeS000G024082P08AtanP5 q11EdgeS000G024082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_272d386c2a27f068 : q11EdgeS000G024082P08AtanP6 = N3.frac (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanP6_exact : (q11EdgeS000G024082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P08AtanP6 = N3.frac (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_272d386c2a27f068
  have hBridge2 : q11EdgeS000G024082P08AtanP5 = N3.frac (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_abdecbfcdb11ecdd
  have hBridge3 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40937388247 : Int) * (40937388247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1675869756485613733009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P08AtanDown ^ 2) = (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanDown) := pow_two q11EdgeS000G024082P08AtanDown
  have hBridge10 : (q11EdgeS000G024082P08AtanDown ^ 2) = N3.frac (1675869756485613733009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13219082645006821831457070855337707794011843123558610612660230790181806982370572442075361263107185321124049 : Int) * (1675869756485613733009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P08AtanP5 * (q11EdgeS000G024082P08AtanDown ^ 2)) = N3.frac (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P08AtanP5 * (q11EdgeS000G024082P08AtanDown ^ 2)) = q11EdgeS000G024082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P08AtanDown ^ 2) 5 q11EdgeS000G024082P08AtanP5 q11EdgeS000G024082P08AtanP6 q11EdgeS000G024082P08AtanP5_exact hBridge19
def q11EdgeS000G024082P08AtanSeries : QI := ⟨((821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Rat) / (6435 * 2 ^ 520)), ((821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G024082P08AtanShifted : QI := ⟨((821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Rat) / (6435 * 2 ^ 520)), ((821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G024082P08AtanPositive : QI := ⟨((646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651 : Rat) / (122737884521484375 * 2 ^ 520)), ((646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G024082P08AtanValue : QI := ⟨((52693448083 : Rat) / 34359738368), ((843095169329 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3f2b9e9cd84e4e8f : q11EdgeS000G024082P08AtanSeries.lo = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ffc93646dcbd005 : q11EdgeS000G024082P08AtanSeries.hi = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanSeries_exact : atser q11EdgeS000G024082P08AtanRatio = q11EdgeS000G024082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P08AtanRatio q11EdgeS000G024082P08AtanDown q11EdgeS000G024082P08AtanUp q11EdgeS000G024082P08AtanH0 q11EdgeS000G024082P08AtanP6 q11EdgeS000G024082P08AtanSeries
    q11EdgeS000G024082P08AtanDown_exact q11EdgeS000G024082P08AtanUp_exact q11EdgeS000G024082P08AtanH0_exact q11EdgeS000G024082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08AtanDown = N3.frac (40937388247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P08AtanUp = N3.frac (5117173531) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G024082P08AtanH0 = N3.frac (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9b68af94be320a9
  have hBridge7 : q11EdgeS000G024082P08AtanP6 = N3.frac (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_272d386c2a27f068
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40937388247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40937388247 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (40937388247 : Int) * (1277623540478644983706581953169883215507134567413889901095448253653138314097461868909433131890936619909830755735618339683139 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (52302570910081009910475334546239081540864338784696805621656795764296659234198829924823682600904429669718611779610430058222188202667333 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanH0) = N3.frac (52302570910081009910475334546239081540864338784696805621656795764296659234198829924823682600904429669718611779610430058222188202667333) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40937388247 : Int) * (22153460813250785191215682762654342062139086691799772174725695217265051293360136654587234949399768068238695337643861858855033441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) = N3.frac (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) / (13 : Rat)) = N3.frac (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((52302570910081009910475334546239081540864338784696805621656795764296659234198829924823682600904429669718611779610430058222188202667333 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanH0) - ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) / (13 : Rat))) = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((52302570910081009910475334546239081540864338784696805621656795764296659234198829924823682600904429669718611779610430058222188202667333 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (906904826326747755550394539169966353258130391216198104702893305836170422300653407421813370653785705021240660505875527132383618864385367927 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (821989069270485301774874941696346383241098409873078330813207839292396784119693747875523426242247043500416309549150436614168229976995708344499375250007488255769 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanH0) + ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) / (13 : Rat))) = N3.frac (821989069270485301774874941696346383241098409873078330813207839292396784119693747875523426242247043500416309549150436614168229976995708344499375250007488255769) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5117173531 : Int) * 1099511627776 - (40937388247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P08AtanUp - q11EdgeS000G024082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((821989069270485301774874941696346383241098409873078330813207839292396784119693747875523426242247043500416309549150436614168229976995708344499375250007488255769 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanH0) + ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P08AtanUp - q11EdgeS000G024082P08AtanDown)) = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P08AtanSeries.lo = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f2b9e9cd84e4e8f
  have hBridge52 : q11EdgeS000G024082P08AtanSeries.hi = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ffc93646dcbd005
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanH0) - ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) / (13 : Rat))) = q11EdgeS000G024082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanH0) + ((q11EdgeS000G024082P08AtanDown * q11EdgeS000G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P08AtanUp - q11EdgeS000G024082P08AtanDown)) = q11EdgeS000G024082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cad7f43eed4490a9 : q11EdgeS000G024082P08AtanShifted.lo = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_542244357c58faa4 : q11EdgeS000G024082P08AtanShifted.hi = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanShifted_exact : atanS q11EdgeS000G024082P08AtanReduced = q11EdgeS000G024082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P08AtanReduced q11EdgeS000G024082P08AtanRatio q11EdgeS000G024082P08AtanIndex q11EdgeS000G024082P08AtanSeries q11EdgeS000G024082P08AtanShifted
    q11EdgeS000G024082P08AtanIndex_exact q11EdgeS000G024082P08AtanRatio_exact q11EdgeS000G024082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08AtanSeries.lo = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f2b9e9cd84e4e8f
  have hBridge5 : q11EdgeS000G024082P08AtanSeries.hi = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ffc93646dcbd005
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P08AtanSeries.lo) = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P08AtanSeries.hi) = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P08AtanShifted.lo = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cad7f43eed4490a9
  have hBridge17 : q11EdgeS000G024082P08AtanShifted.hi = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_542244357c58faa4
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P08AtanSeries.lo) = q11EdgeS000G024082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P08AtanSeries.hi) = q11EdgeS000G024082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_600b41143753787d : q11EdgeS000G024082P08AtanPositive.lo = N3.frac (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d65279394538594 : q11EdgeS000G024082P08AtanPositive.hi = N3.frac (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P08AtanPositive_exact : atanP q11EdgeS000G024082P08AtanMagnitude = q11EdgeS000G024082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P08AtanMagnitude q11EdgeS000G024082P08AtanReduced q11EdgeS000G024082P08AtanShifted q11EdgeS000G024082P08AtanPositive
    q11EdgeS000G024082P08AtanReduced_exact q11EdgeS000G024082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08AtanMagnitude = N3.frac (5779527283360975547471) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (5779527283360975547471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5564341971710975547470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P08AtanShifted.lo = N3.frac (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cad7f43eed4490a9
  have hBridge24 : q11EdgeS000G024082P08AtanShifted.hi = N3.frac (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_542244357c58faa4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (821989069290573753696158351705286961414817435050570559861256928648175459154883015014828618007721213273629880383563922915934481595327916067995595365953465538329 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P08AtanShifted.hi) = N3.frac (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (821989069270485300877039163632866105246207816094811641087658751988360660463829375097714708164600170152821072601902588643139976076178936483439592574265974008039 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P08AtanShifted.lo) = N3.frac (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P08AtanPositive.lo = N3.frac (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_600b41143753787d
  have hBridge46 : q11EdgeS000G024082P08AtanPositive.hi = N3.frac (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d65279394538594
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P08AtanShifted.hi) = q11EdgeS000G024082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P08AtanShifted.lo) = q11EdgeS000G024082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P08AtanValue_exact : atanI q11EdgeS000G024082P08AtanArgument = q11EdgeS000G024082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P08AtanArgument q11EdgeS000G024082P08AtanMagnitude q11EdgeS000G024082P08AtanPositive q11EdgeS000G024082P08AtanValue
    q11EdgeS000G024082P08AtanMagnitude_exact q11EdgeS000G024082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08AtanArgument = N3.frac (5779527283360975547471) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (5779527283360975547471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779527283360975547471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P08AtanPositive.lo = N3.frac (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_600b41143753787d
  have hBridge10 : q11EdgeS000G024082P08AtanPositive.hi = N3.frac (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d65279394538594
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1686190338656 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67094401590875368149996880783398070928481125711108522862833457271086551044008759649749825176710580994664598520568016189922070862096210586363784880015074148587535535676850176 rfl
  have hInt13 : (646075316395317960500881323289568415488729878500967963912442326979483015432574670235098200051715094162558221087565559939878909866147027708489617703303765373049287610545968651 : Int) * 1099511627776 < ((1686190338656 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 354190969645358090520700633198313939961800705614633915543666141802885868553272855563727035705633284030654517726648964948964190055359239499599596620737617051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P08AtanPositive.lo) = N3.frac (1686190338656) 1099511627776 := root129_rdn_cert (1686190338656 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1686190338658 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67094422735897165954672298229671279918020035570375794742999787962788330821853833519164738163513189744894800462725748230115575091176279531698931236471307363696921888300204031 rfl
  have hInt17 : (646075316395701117333186404093053752554586448707819557543355493350845133666535528977178151067302535318169840769892877834356596937540220531675122669536693325579667567366138357 : Int) * 1099511627776 ≤ (1686190338658 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 354190948500336292716025215752040730972261795755366643663499811111184088775427781694312122718830675280424315784491232908770685826279170554264450264281383836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G024082P08AtanPositive.hi) = N3.frac (1686190338658) 1099511627776 := root129_rup_cert (1686190338658 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P08AtanValue.lo = N3.frac (52693448083) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G024082P08AtanValue.hi = N3.frac (843095169329) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686190338656 : Int) * 34359738368 = (52693448083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P08AtanPositive.lo) = q11EdgeS000G024082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686190338658 : Int) * 549755813888 = (843095169329 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P08AtanPositive.hi) = q11EdgeS000G024082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P08 : EV := ⟨⟨((-126679470213 : Rat) / 137438953472), ((-1013435759713 : Rat) / 1099511627776)⟩, ⟨((319349837011 : Rat) / 2199023255552), ((159674920227 : Rat) / 1099511627776)⟩, ⟨((52693448083 : Rat) / 34359738368), ((843095169329 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G024082P08AtU_exact : edge q11EdgeS000G024082P08U q11EdgeS000G024082Y = q11EdgeS000G024082P08 := by
  refine q11Edge082_exact q11EdgeS000G024082P08U q11EdgeS000G024082Y q11EdgeS000G024082P08LogArgument q11EdgeS000G024082P08AtanArgument q11EdgeS000G024082P08LogValue q11EdgeS000G024082P08AtanValue q11EdgeS000G024082P08
    q11EdgeS000G024082P08LogArgument_exact q11EdgeS000G024082P08AtanArgument_exact q11EdgeS000G024082P08LogValue_exact q11EdgeS000G024082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P08U = N3.frac (5779527283360975547471) (5001765973888747645000) := rfl
  have hBridge5 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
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
  have hInt17 : 0 < (5001765973888747645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001765973888747644999 rfl
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (5779527283360975547471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779527283360975547471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P08LogValue.lo = N3.frac (319349837011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G024082P08LogValue.hi = N3.frac (159674920227) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319349837011 : Int) * (2199023255552 : Int) = (319349837011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) = N3.frac (319349837011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159674920227 : Int) * (1099511627776 : Int) = (159674920227 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) = N3.frac (159674920227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P08AtanValue.lo = N3.frac (52693448083) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G024082P08AtanValue.hi = N3.frac (843095169329) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319349837011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879673418541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879673418541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5779527283360975547471 : Int) * (-1879673418541 : Int) * (10998999695410053671768073175040000 : Int) = (-10863623806266103695427523597059811 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10863623806266103695427523597059811) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268530266001222013470900224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (52693448083 : Int) * (268530266001222013470900224 : Int) = (17716962574458515729609375 : Int) * 1000353194777749529 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.lo) = N3.frac (17716962574458515729609375) (268530266001222013470900224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268530266001222013470900224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10863623806266103695427523597059811 : Int) * 268530266001222013470900224 + (17716962574458515729609375 : Int) * 10998999695410053671768073175040000) * (10998999695410053671768073175040000 : Int) = (-10137937019216282891142723597059811 : Int) * 10998999695410053671768073175040000 * 268530266001222013470900224 := rfl
  have hBridge57 : ((q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.lo)) = N3.frac (-10137937019216282891142723597059811) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159674920227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939836707549 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) - (1 : Rat)) = N3.frac (-939836707549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5779527283360975547471 : Int) * (-939836707549 : Int) * (5499499847705026835884036587520000 : Int) = (-5431811893183595629407842393558579 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5431811893183595629407842393558579) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (843095169329 : Int) * (4296484256019552215534403584 : Int) = (283471401191672478723203125 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.hi) = N3.frac (283471401191672478723203125) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5431811893183595629407842393558579 : Int) * 4296484256019552215534403584 + (283471401191672478723203125 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-5068968499658254856642142393558579 : Int) * 5499499847705026835884036587520000 * 4296484256019552215534403584 := rfl
  have hBridge77 : ((q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.hi)) = N3.frac (-5068968499658254856642142393558579) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998999695410053671768073175040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1013435761704 : Int) * 10998999695410053671768073175040000 ≤ (-10137937019216282891142723597059811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10887142023363803633793400427249664 rfl
  have hInt80 : (-10137937019216282891142723597059811 : Int) * 1099511627776 < ((-1013435761704 : Int)+1) * 10998999695410053671768073175040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111857672046250037974672747790335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.lo))) = N3.frac (-1013435761704) 1099511627776 := root129_rdn_cert (-1013435761704 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1013435759713 : Int)-1) * 5499499847705026835884036587520000 < (-5068968499658254856642142393558579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1454873658836707216733237669789695 rfl
  have hInt84 : (-5068968499658254856642142393558579 : Int) * 1099511627776 ≤ (-1013435759713 : Int) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4044626188868319619150798917730304 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.hi))) = N3.frac (-1013435759713) 1099511627776 := root129_rup_cert (-1013435759713 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P08.g.lo = N3.frac (-126679470213) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1013435761704 : Int) * 137438953472 = (-126679470213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.lo))) = q11EdgeS000G024082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P08.g.hi = N3.frac (-1013435759713) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1013435759713 : Int) * 1099511627776 = (-1013435759713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P08AtanValue.hi))) = q11EdgeS000G024082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P08.l.lo = N3.frac (319349837011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319349837011 : Int) * 2199023255552 = (319349837011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.lo) = q11EdgeS000G024082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P08.l.hi = N3.frac (159674920227) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159674920227 : Int) * 1099511627776 = (159674920227 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P08LogValue.hi) = q11EdgeS000G024082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P08.a.lo = N3.frac (52693448083) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52693448083 : Int) * 34359738368 = (52693448083 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G024082P08AtanValue.lo = q11EdgeS000G024082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P08.a.hi = N3.frac (843095169329) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (843095169329 : Int) * 549755813888 = (843095169329 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G024082P08AtanValue.hi = q11EdgeS000G024082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P08_exact : edge (q11EdgeS000G024082X - pinnedEdge 8) q11EdgeS000G024082Y = q11EdgeS000G024082P08 := by
  rw [q11EdgeS000G024082P08U_exact]
  exact q11EdgeS000G024082P08AtU_exact

end Li2Lean.P0.Q11Data
end
