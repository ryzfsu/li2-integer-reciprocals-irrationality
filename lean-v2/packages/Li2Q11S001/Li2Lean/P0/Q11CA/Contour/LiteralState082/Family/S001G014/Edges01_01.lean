/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082P01U : Rat := ((12690507728865475543 : Rat) / 6260933494163222500)
def q11EdgeS001G014082P01LogArgument : Rat := ((161407338521027839569984540523531144849 : Rat) / 39199288218334898470475471584506250000)
def q11EdgeS001G014082P01AtanArgument : Rat := ((12690507728865475543 : Rat) / 598625178750000000)
theorem q11EdgeS001G014082P01U_exact : q11EdgeS001G014082X - pinnedEdge 1 = q11EdgeS001G014082P01U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (12 : Int) * 12521866988326445000) * (6260933494163222500 : Int) = (12690507728865475543 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 1) = N3.frac (12690507728865475543) (6260933494163222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P01U = N3.frac (12690507728865475543) (6260933494163222500) := rfl
  have hInt9 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12690507728865475543 : Int) * 6260933494163222500 = (12690507728865475543 : Int) * 6260933494163222500 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 1) = q11EdgeS001G014082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P01LogArgument_exact : q11EdgeS001G014082P01U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P01LogArgument := by
  have hBridge1 : q11EdgeS001G014082P01U = N3.frac (12690507728865475543) (6260933494163222500) := rfl
  have hInt2 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12690507728865475543 : Int) * (12690507728865475543 : Int) * (39199288218334898470475471584506250000 : Int) = (161048986416394370118422040523531144849 : Int) * 6260933494163222500 * 6260933494163222500 := rfl
  have hBridge6 : (q11EdgeS001G014082P01U * q11EdgeS001G014082P01U) = N3.frac (161048986416394370118422040523531144849) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01U ^ 2) = (q11EdgeS001G014082P01U * q11EdgeS001G014082P01U) := pow_two q11EdgeS001G014082P01U
  have hBridge8 : (q11EdgeS001G014082P01U ^ 2) = N3.frac (161048986416394370118422040523531144849) (39199288218334898470475471584506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((161048986416394370118422040523531144849 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 39199288218334898470475471584506250000) * (39199288218334898470475471584506250000 : Int) = (161407338521027839569984540523531144849 : Int) * 39199288218334898470475471584506250000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P01U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (161407338521027839569984540523531144849) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P01LogArgument = N3.frac (161407338521027839569984540523531144849) (39199288218334898470475471584506250000) := rfl
  have hInt23 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161407338521027839569984540523531144849 : Int) * 39199288218334898470475471584506250000 = (161407338521027839569984540523531144849 : Int) * 39199288218334898470475471584506250000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P01U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P01AtanArgument_exact : q11EdgeS001G014082P01U / q11EdgeS001G014082Y = q11EdgeS001G014082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P01U = N3.frac (12690507728865475543) (6260933494163222500) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12690507728865475543 : Int) * 2504373397665289 * (598625178750000000 : Int) = (12690507728865475543 : Int) * 6260933494163222500 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P01U / q11EdgeS001G014082Y) = N3.frac (12690507728865475543) (598625178750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P01AtanArgument = N3.frac (12690507728865475543) (598625178750000000) := rfl
  have hInt10 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12690507728865475543 : Int) * 598625178750000000 = (12690507728865475543 : Int) * 598625178750000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P01U / q11EdgeS001G014082Y) = q11EdgeS001G014082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P01LogK : Int := 2
def q11EdgeS001G014082P01LogDown : Rat := ((70739982463 : Rat) / 68719476736)
def q11EdgeS001G014082P01LogUp : Rat := ((1131839719409 : Rat) / 1099511627776)
def q11EdgeS001G014082P01LogY : Rat := ((2020505727 : Rat) / 139459459199)
theorem q11EdgeS001G014082P01LogK_exact : logRed q11EdgeS001G014082P01LogArgument = q11EdgeS001G014082P01LogK := by
  have hBridge1 : q11EdgeS001G014082P01LogArgument = N3.frac (161407338521027839569984540523531144849) (39199288218334898470475471584506250000) := rfl
  have hInt2 : (39199288218334898470475471584506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16963987888549842674080230187809292351 : Int) * 161407338521027839569984540523531144849 + (69851067716915036017430941069143355211 : Int) * 39199288218334898470475471584506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P01LogArgument.num = (161407338521027839569984540523531144849 : Int) ∧ q11EdgeS001G014082P01LogArgument.den = (39199288218334898470475471584506250000 : Nat) := N3.canonical hInt2 (-16963987888549842674080230187809292351) (69851067716915036017430941069143355211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 161407338521027839569984540523531144849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (161407338521027839569984540523531144849 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 161407338521027839569984540523531144849 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39199288218334898470475471584506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39199288218334898470475471584506250000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39199288218334898470475471584506250000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161407338521027839569984540523531144849 : Int) * 1 * (156797152873339593881901886338025000000 : Int) = (161407338521027839569984540523531144849 : Int) * 39199288218334898470475471584506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P01LogArgument / pow2z (2 : Int)) = N3.frac (161407338521027839569984540523531144849) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (161407338521027839569984540523531144849 : Int) * 3 ≤ (4 : Int) * 156797152873339593881901886338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142966595930274856817653923781506565453 rfl
  have hBridge42 : (q11EdgeS001G014082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt45 : (2 : Int) * 156797152873339593881901886338025000000 ≤ (161407338521027839569984540523531144849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170627709816404330946149848894543434547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 161407338521027839569984540523531144849 : Int) - (Nat.log2 39199288218334898470475471584506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G014082P01LogDown_exact : rdn (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK) = q11EdgeS001G014082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogArgument = N3.frac (161407338521027839569984540523531144849) (39199288218334898470475471584506250000) := rfl
  have hInt10 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161407338521027839569984540523531144849 : Int) * 1 * (156797152873339593881901886338025000000 : Int) = (161407338521027839569984540523531144849 : Int) * 39199288218334898470475471584506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK) = N3.frac (161407338521027839569984540523531144849) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (156797152873339593881901886338025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131839719408 : Int) * 156797152873339593881901886338025000000 ≤ (161407338521027839569984540523531144849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113221387017781499967039663467627725824 rfl
  have hInt18 : (161407338521027839569984540523531144849 : Int) * 1099511627776 < ((1131839719408 : Int)+1) * 156797152873339593881901886338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43575765855558093914862222870397274175 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK)) = N3.frac (1131839719408) 1099511627776 := root129_rdn_cert (1131839719408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P01LogDown = N3.frac (70739982463) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131839719408 : Int) * 68719476736 = (70739982463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK)) = q11EdgeS001G014082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P01LogUp_exact : rup (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK) = q11EdgeS001G014082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogArgument = N3.frac (161407338521027839569984540523531144849) (39199288218334898470475471584506250000) := rfl
  have hInt10 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161407338521027839569984540523531144849 : Int) * 1 * (156797152873339593881901886338025000000 : Int) = (161407338521027839569984540523531144849 : Int) * 39199288218334898470475471584506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK) = N3.frac (161407338521027839569984540523531144849) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (156797152873339593881901886338025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131839719409 : Int)-1) * 156797152873339593881901886338025000000 < (161407338521027839569984540523531144849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113221387017781499967039663467627725823 rfl
  have hInt18 : (161407338521027839569984540523531144849 : Int) * 1099511627776 ≤ (1131839719409 : Int) * 156797152873339593881901886338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43575765855558093914862222870397274176 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK)) = N3.frac (1131839719409) 1099511627776 := root129_rup_cert (1131839719409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P01LogUp = N3.frac (1131839719409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131839719409 : Int) * 1099511627776 = (1131839719409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P01LogArgument / pow2z q11EdgeS001G014082P01LogK)) = q11EdgeS001G014082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P01LogY_exact : logCoordinate q11EdgeS001G014082P01LogDown = q11EdgeS001G014082P01LogY := by
  have hBridge1 : q11EdgeS001G014082P01LogDown = N3.frac (70739982463) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70739982463 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (2020505727 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P01LogDown - (1 : Rat)) = N3.frac (2020505727) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70739982463 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139459459199 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P01LogDown + (1 : Rat)) = N3.frac (139459459199) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2020505727 : Int) * 68719476736 * (139459459199 : Int) = (2020505727 : Int) * 68719476736 * (139459459199 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P01LogDown - (1 : Rat)) / (q11EdgeS001G014082P01LogDown + (1 : Rat))) = N3.frac (2020505727) (139459459199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P01LogDown = ((q11EdgeS001G014082P01LogDown - (1 : Rat)) / (q11EdgeS001G014082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P01LogDown = N3.frac (2020505727) (139459459199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt23 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2020505727 : Int) * 139459459199 = (2020505727 : Int) * 139459459199 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P01LogDown = q11EdgeS001G014082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P01LogH0 : Rat := ((1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372 : Rat) / 1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385)
def q11EdgeS001G014082P01LogH1 : Rat := ((55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809 : Rat) / 165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155)
def q11EdgeS001G014082P01LogH2 : Rat := ((566557125974079711838872397302992015249742623401289446471936036422752 : Rat) / 2832360897186816904580886377161537044700074455298493547885974345248385)
def q11EdgeS001G014082P01LogH3 : Rat := ((4161553684507603302591086802285714427482650935 : Rat) / 29126119845053442125624295436039313724446246477)
def q11EdgeS001G014082P01LogH4 : Rat := ((213975090351388561124372 : Rat) / 1925445135247677026438499)
def q11EdgeS001G014082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P01LogP1 : Rat := ((4082443392839798529 : Rat) / 19448940760077545721601)
def q11EdgeS001G014082P01LogP2 : Rat := ((16666344055741325575360002305310563841 : Rat) / 378261296689005741891224616052458619798003201)
def q11EdgeS001G014082P01LogP3 : Rat := ((68039406173156025478268498655117286441921009073832389889 : Rat) / 7356781551134589362547756823796200116104089494281801423080452844801)
def q11EdgeS001G014082P01LogP4 : Rat := ((277767024184344217216990821420480859657397590755835987572315756909336673281 : Rat) / 143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401)
def q11EdgeS001G014082P01LogP5 : Rat := ((1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649 : Rat) / 2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001)
def q11EdgeS001G014082P01LogP6 : Rat := ((4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321 : Rat) / 54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601)
theorem q11EdgeS001G014082P01LogH6_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 6 0 = q11EdgeS001G014082P01LogH6 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P01LogH5_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 5 1 = q11EdgeS001G014082P01LogH5 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4082443392839798529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19448940760077545721601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH6)) = q11EdgeS001G014082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 5 0 q11EdgeS001G014082P01LogH6 q11EdgeS001G014082P01LogH5 q11EdgeS001G014082P01LogH6_exact hBridge32
theorem q11EdgeS001G014082P01LogH4_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 4 2 = q11EdgeS001G014082P01LogH4 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH4 = N3.frac (213975090351388561124372) (1925445135247677026438499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213938348360853002937611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4082443392839798529 : Int) * (1 : Int) * (213938348360853002937611 : Int) = (4082443392839798529 : Int) * 19448940760077545721601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH5) = N3.frac (4082443392839798529) (213938348360853002937611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213938348360853002937611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1925445135247677026438499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213938348360853002937611 + (4082443392839798529 : Int) * 9) * (1925445135247677026438499 : Int) = (213975090351388561124372 : Int) * 9 * 213938348360853002937611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH5)) = N3.frac (213975090351388561124372) (1925445135247677026438499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1925445135247677026438499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1925445135247677026438499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213975090351388561124372 : Int) * 1925445135247677026438499 = (213975090351388561124372 : Int) * 1925445135247677026438499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH5)) = q11EdgeS001G014082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 4 1 q11EdgeS001G014082P01LogH5 q11EdgeS001G014082P01LogH4 q11EdgeS001G014082P01LogH5_exact hBridge32
theorem q11EdgeS001G014082P01LogH3_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 3 3 = q11EdgeS001G014082P01LogH3 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH3 = N3.frac (4161553684507603302591086802285714427482650935) (29126119845053442125624295436039313724446246477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P01LogH4 = N3.frac (213975090351388561124372) (1925445135247677026438499) := rfl
  have hInt19 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1925445135247677026438499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4160874263579063160803470776577044817778035211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4082443392839798529 : Int) * (213975090351388561124372 : Int) * (4160874263579063160803470776577044817778035211 : Int) = (97060132648591683945146529809944243516532 : Int) * 19448940760077545721601 * 1925445135247677026438499 := rfl
  have hBridge23 : ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH4) = N3.frac (97060132648591683945146529809944243516532) (4160874263579063160803470776577044817778035211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4160874263579063160803470776577044817778035211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29126119845053442125624295436039313724446246477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4160874263579063160803470776577044817778035211 + (97060132648591683945146529809944243516532 : Int) * 7) * (29126119845053442125624295436039313724446246477 : Int) = (4161553684507603302591086802285714427482650935 : Int) * 7 * 4160874263579063160803470776577044817778035211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH4)) = N3.frac (4161553684507603302591086802285714427482650935) (29126119845053442125624295436039313724446246477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29126119845053442125624295436039313724446246477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29126119845053442125624295436039313724446246477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4161553684507603302591086802285714427482650935 : Int) * 29126119845053442125624295436039313724446246477 = (4161553684507603302591086802285714427482650935 : Int) * 29126119845053442125624295436039313724446246477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH4)) = q11EdgeS001G014082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 3 2 q11EdgeS001G014082P01LogH4 q11EdgeS001G014082P01LogH3 q11EdgeS001G014082P01LogH4_exact hBridge32
theorem q11EdgeS001G014082P01LogH2_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 2 4 = q11EdgeS001G014082P01LogH2 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH2 = N3.frac (566557125974079711838872397302992015249742623401289446471936036422752) (2832360897186816904580886377161537044700074455298493547885974345248385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P01LogH3 = N3.frac (4161553684507603302591086802285714427482650935) (29126119845053442125624295436039313724446246477) := rfl
  have hInt19 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29126119845053442125624295436039313724446246477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566472179437363380916177275432307408940014891059698709577194869049677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4082443392839798529 : Int) * (4161553684507603302591086802285714427482650935 : Int) * (566472179437363380916177275432307408940014891059698709577194869049677 : Int) = (16989307343266184539024374136921261945546468318147378948233474615 : Int) * 19448940760077545721601 * 29126119845053442125624295436039313724446246477 := rfl
  have hBridge23 : ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH3) = N3.frac (16989307343266184539024374136921261945546468318147378948233474615) (566472179437363380916177275432307408940014891059698709577194869049677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566472179437363380916177275432307408940014891059698709577194869049677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2832360897186816904580886377161537044700074455298493547885974345248385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 566472179437363380916177275432307408940014891059698709577194869049677 + (16989307343266184539024374136921261945546468318147378948233474615 : Int) * 5) * (2832360897186816904580886377161537044700074455298493547885974345248385 : Int) = (566557125974079711838872397302992015249742623401289446471936036422752 : Int) * 5 * 566472179437363380916177275432307408940014891059698709577194869049677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH3)) = N3.frac (566557125974079711838872397302992015249742623401289446471936036422752) (2832360897186816904580886377161537044700074455298493547885974345248385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2832360897186816904580886377161537044700074455298493547885974345248385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2832360897186816904580886377161537044700074455298493547885974345248385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (566557125974079711838872397302992015249742623401289446471936036422752 : Int) * 2832360897186816904580886377161537044700074455298493547885974345248385 = (566557125974079711838872397302992015249742623401289446471936036422752 : Int) * 2832360897186816904580886377161537044700074455298493547885974345248385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH3)) = q11EdgeS001G014082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 2 3 q11EdgeS001G014082P01LogH3 q11EdgeS001G014082P01LogH2 q11EdgeS001G014082P01LogH3_exact hBridge32
theorem q11EdgeS001G014082P01LogH1_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 1 5 = q11EdgeS001G014082P01LogH1 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH1 = N3.frac (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809) (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P01LogH2 = N3.frac (566557125974079711838872397302992015249742623401289446471936036422752) (2832360897186816904580886377161537044700074455298493547885974345248385) := rfl
  have hInt19 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2832360897186816904580886377161537044700074455298493547885974345248385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55086419300546490099767039265475740929506402084963229396331086975634687879341859520404864385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4082443392839798529 : Int) * (566557125974079711838872397302992015249742623401289446471936036422752 : Int) * (55086419300546490099767039265475740929506402084963229396331086975634687879341859520404864385 : Int) = (2312937395599187123865368621231827298758831264310818087789696839191091344024701551731808 : Int) * 19448940760077545721601 * 2832360897186816904580886377161537044700074455298493547885974345248385 := rfl
  have hBridge23 : ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH2) = N3.frac (2312937395599187123865368621231827298758831264310818087789696839191091344024701551731808) (55086419300546490099767039265475740929506402084963229396331086975634687879341859520404864385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55086419300546490099767039265475740929506402084963229396331086975634687879341859520404864385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55086419300546490099767039265475740929506402084963229396331086975634687879341859520404864385 + (2312937395599187123865368621231827298758831264310818087789696839191091344024701551731808 : Int) * 3) * (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 : Int) = (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809 : Int) * 3 * 55086419300546490099767039265475740929506402084963229396331086975634687879341859520404864385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH2)) = N3.frac (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809) (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809 : Int) * 165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 = (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809 : Int) * 165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH2)) = q11EdgeS001G014082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 1 4 q11EdgeS001G014082P01LogH2 q11EdgeS001G014082P01LogH1 q11EdgeS001G014082P01LogH2_exact hBridge32
theorem q11EdgeS001G014082P01LogH0_exact : hsum (q11EdgeS001G014082P01LogY ^ 2) 0 6 = q11EdgeS001G014082P01LogH0 := by
  have hBridge1 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt2 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge6 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge8 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P01LogH0 = N3.frac (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372) (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P01LogH1 = N3.frac (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809) (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155) := rfl
  have hInt19 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4082443392839798529 : Int) * (55093358112733287661138635371339436411402678578756161850594456066152261153373933625060059809 : Int) * (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) = (74971838605561640790464729438260074938884428690976017607780354603637585130453169813100106538548635964083406987 : Int) * 19448940760077545721601 * 165259257901639470299301117796427222788519206254889688188993260926904063638025578561214593155 := rfl
  have hBridge23 : ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH1) = N3.frac (74971838605561640790464729438260074938884428690976017607780354603637585130453169813100106538548635964083406987) (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 + (74971838605561640790464729438260074938884428690976017607780354603637585130453169813100106538548635964083406987 : Int) * 1) * (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) = (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372 : Int) * 1 * 1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH1)) = N3.frac (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372) (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372 : Int) * 1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 = (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372 : Int) * 1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P01LogY ^ 2) * q11EdgeS001G014082P01LogH1)) = q11EdgeS001G014082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 0 5 q11EdgeS001G014082P01LogH1 q11EdgeS001G014082P01LogH0 q11EdgeS001G014082P01LogH1_exact hBridge32
theorem q11EdgeS001G014082P01LogP0_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P01LogP0 := by
  have hBridge1 : q11EdgeS001G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P01LogP1_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P01LogP1 := by
  have hBridge1 : q11EdgeS001G014082P01LogP1 = N3.frac (4082443392839798529) (19448940760077545721601) := rfl
  have hBridge2 : q11EdgeS001G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt4 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge8 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge10 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4082443392839798529 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 1 * 19448940760077545721601 := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogP0 * (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4082443392839798529 : Int) * 19448940760077545721601 = (4082443392839798529 : Int) * 19448940760077545721601 := rfl
  have hBridge19 : (q11EdgeS001G014082P01LogP0 * (q11EdgeS001G014082P01LogY ^ 2)) = q11EdgeS001G014082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 0 q11EdgeS001G014082P01LogP0 q11EdgeS001G014082P01LogP1 q11EdgeS001G014082P01LogP0_exact hBridge19
theorem q11EdgeS001G014082P01LogP2_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P01LogP2 := by
  have hBridge1 : q11EdgeS001G014082P01LogP2 = N3.frac (16666344055741325575360002305310563841) (378261296689005741891224616052458619798003201) := rfl
  have hBridge2 : q11EdgeS001G014082P01LogP1 = N3.frac (4082443392839798529) (19448940760077545721601) := rfl
  have hBridge3 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt4 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge8 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge10 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge9.trans hBridge8
  have hInt11 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (378261296689005741891224616052458619798003201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4082443392839798529 : Int) * (4082443392839798529 : Int) * (378261296689005741891224616052458619798003201 : Int) = (16666344055741325575360002305310563841 : Int) * 19448940760077545721601 * 19448940760077545721601 := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogP1 * (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (16666344055741325575360002305310563841) (378261296689005741891224616052458619798003201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (378261296689005741891224616052458619798003201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (378261296689005741891224616052458619798003201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16666344055741325575360002305310563841 : Int) * 378261296689005741891224616052458619798003201 = (16666344055741325575360002305310563841 : Int) * 378261296689005741891224616052458619798003201 := rfl
  have hBridge19 : (q11EdgeS001G014082P01LogP1 * (q11EdgeS001G014082P01LogY ^ 2)) = q11EdgeS001G014082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 1 q11EdgeS001G014082P01LogP1 q11EdgeS001G014082P01LogP2 q11EdgeS001G014082P01LogP1_exact hBridge19
theorem q11EdgeS001G014082P01LogP3_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P01LogP3 := by
  have hBridge1 : q11EdgeS001G014082P01LogP3 = N3.frac (68039406173156025478268498655117286441921009073832389889) (7356781551134589362547756823796200116104089494281801423080452844801) := rfl
  have hBridge2 : q11EdgeS001G014082P01LogP2 = N3.frac (16666344055741325575360002305310563841) (378261296689005741891224616052458619798003201) := rfl
  have hBridge3 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt4 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge8 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge10 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge9.trans hBridge8
  have hInt11 : (378261296689005741891224616052458619798003201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7356781551134589362547756823796200116104089494281801423080452844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16666344055741325575360002305310563841 : Int) * (4082443392839798529 : Int) * (7356781551134589362547756823796200116104089494281801423080452844801 : Int) = (68039406173156025478268498655117286441921009073832389889 : Int) * 378261296689005741891224616052458619798003201 * 19448940760077545721601 := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogP2 * (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (68039406173156025478268498655117286441921009073832389889) (7356781551134589362547756823796200116104089494281801423080452844801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7356781551134589362547756823796200116104089494281801423080452844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7356781551134589362547756823796200116104089494281801423080452844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68039406173156025478268498655117286441921009073832389889 : Int) * 7356781551134589362547756823796200116104089494281801423080452844801 = (68039406173156025478268498655117286441921009073832389889 : Int) * 7356781551134589362547756823796200116104089494281801423080452844801 := rfl
  have hBridge19 : (q11EdgeS001G014082P01LogP2 * (q11EdgeS001G014082P01LogY ^ 2)) = q11EdgeS001G014082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 2 q11EdgeS001G014082P01LogP2 q11EdgeS001G014082P01LogP3 q11EdgeS001G014082P01LogP2_exact hBridge19
theorem q11EdgeS001G014082P01LogP4_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P01LogP4 := by
  have hBridge1 : q11EdgeS001G014082P01LogP4 = N3.frac (277767024184344217216990821420480859657397590755835987572315756909336673281) (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401) := rfl
  have hBridge2 : q11EdgeS001G014082P01LogP3 = N3.frac (68039406173156025478268498655117286441921009073832389889) (7356781551134589362547756823796200116104089494281801423080452844801) := rfl
  have hBridge3 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt4 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge8 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge10 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge9.trans hBridge8
  have hInt11 : (7356781551134589362547756823796200116104089494281801423080452844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68039406173156025478268498655117286441921009073832389889 : Int) * (4082443392839798529 : Int) * (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 : Int) = (277767024184344217216990821420480859657397590755835987572315756909336673281 : Int) * 7356781551134589362547756823796200116104089494281801423080452844801 * 19448940760077545721601 := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogP3 * (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (277767024184344217216990821420480859657397590755835987572315756909336673281) (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277767024184344217216990821420480859657397590755835987572315756909336673281 : Int) * 143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 = (277767024184344217216990821420480859657397590755835987572315756909336673281 : Int) * 143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 := rfl
  have hBridge19 : (q11EdgeS001G014082P01LogP3 * (q11EdgeS001G014082P01LogY ^ 2)) = q11EdgeS001G014082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 3 q11EdgeS001G014082P01LogP3 q11EdgeS001G014082P01LogP4 q11EdgeS001G014082P01LogP3_exact hBridge19
theorem q11EdgeS001G014082P01LogP5_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P01LogP5 := by
  have hBridge1 : q11EdgeS001G014082P01LogP5 = N3.frac (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649) (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001) := rfl
  have hBridge2 : q11EdgeS001G014082P01LogP4 = N3.frac (277767024184344217216990821420480859657397590755835987572315756909336673281) (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401) := rfl
  have hBridge3 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt4 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge8 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge10 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge9.trans hBridge8
  have hInt11 : (143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277767024184344217216990821420480859657397590755835987572315756909336673281 : Int) * (4082443392839798529 : Int) * (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 : Int) = (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649 : Int) * 143081608572848026233161140949287638777938706714190206224236589547103085400887946806246401 * 19448940760077545721601 := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogP4 * (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649) (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649 : Int) * 2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 = (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649 : Int) * 2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 := rfl
  have hBridge19 : (q11EdgeS001G014082P01LogP4 * (q11EdgeS001G014082P01LogY ^ 2)) = q11EdgeS001G014082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 4 q11EdgeS001G014082P01LogP4 q11EdgeS001G014082P01LogP5 q11EdgeS001G014082P01LogP4_exact hBridge19
theorem q11EdgeS001G014082P01LogP6_exact : (q11EdgeS001G014082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P01LogP6 := by
  have hBridge1 : q11EdgeS001G014082P01LogP6 = N3.frac (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321) (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601) := rfl
  have hBridge2 : q11EdgeS001G014082P01LogP5 = N3.frac (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649) (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001) := rfl
  have hBridge3 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hInt4 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge8 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge10 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge9.trans hBridge8
  have hInt11 : (2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1133968152630148577745636507481179504606243694710820853585289644460492898715263933739137403649 : Int) * (4082443392839798529 : Int) * (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 : Int) = (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321 : Int) * 2782785728989924773276290305826664509342633681891244259038861289534068565526867891369262835213438440499754208001 * 19448940760077545721601 := rfl
  have hBridge15 : (q11EdgeS001G014082P01LogP5 * (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321) (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321 : Int) * 54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 = (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321 : Int) * 54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 := rfl
  have hBridge19 : (q11EdgeS001G014082P01LogP5 * (q11EdgeS001G014082P01LogY ^ 2)) = q11EdgeS001G014082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01LogY ^ 2) 5 q11EdgeS001G014082P01LogP5 q11EdgeS001G014082P01LogP6 q11EdgeS001G014082P01LogP5_exact hBridge19
def q11EdgeS001G014082P01LogPositive : QI := ⟨((1556108717311 : Rat) / 1099511627776), ((1556108717313 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P01LogPositive_exact : logPos q11EdgeS001G014082P01LogArgument q11EdgeS001G014082P01LogK = q11EdgeS001G014082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P01LogArgument q11EdgeS001G014082P01LogK q11EdgeS001G014082P01LogDown q11EdgeS001G014082P01LogUp q11EdgeS001G014082P01LogY q11EdgeS001G014082P01LogH0 q11EdgeS001G014082P01LogP6 q11EdgeS001G014082P01LogPositive
    q11EdgeS001G014082P01LogDown_exact q11EdgeS001G014082P01LogUp_exact q11EdgeS001G014082P01LogY_exact q11EdgeS001G014082P01LogH0_exact q11EdgeS001G014082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01LogDown = N3.frac (70739982463) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G014082P01LogUp = N3.frac (1131839719409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P01LogY = N3.frac (2020505727) (139459459199) := rfl
  have hBridge7 : q11EdgeS001G014082P01LogH0 = N3.frac (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372) (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385) := rfl
  have hBridge8 : q11EdgeS001G014082P01LogP6 = N3.frac (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321) (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70739982463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70739982462 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139459459199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139459459198 rfl
  have hInt15 : (0 : Int) * 139459459199 ≤ (2020505727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2020505727 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G014082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2020505727 : Int) * (1071447477499726599352162232472704096171852851956820015747569376825220035312974591346979291663712348228369453487372 : Int) * (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) = (2164865764467901234925278280544203997491587463580037998526194112205178159385007399222056302956934157676038784643095248179444 : Int) * 139459459199 * 1071372505661121037711371767743265836096913967528129039729961596470616397727844138177166191557173799592405370080385 := rfl
  have hBridge21 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0) = N3.frac (2164865764467901234925278280544203997491587463580037998526194112205178159385007399222056302956934157676038784643095248179444) (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2164865764467901234925278280544203997491587463580037998526194112205178159385007399222056302956934157676038784643095248179444 : Int) * (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) = (4329731528935802469850556561088407994983174927160075997052388224410356318770014798444112605913868315352077569286190496358888 : Int) * 1 * 149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) = N3.frac (4329731528935802469850556561088407994983174927160075997052388224410356318770014798444112605913868315352077569286190496358888) (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7547857594610096688254053380577563536166246753849129903435292099006322429129472046293804737179881931358857854530161364101096080874280473499049599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2020505727 : Int) * (4629360792395702267707518273442727508096985176567128123648737650657219258879909470785291986707777798721309432321 : Int) * (7547857594610096688254053380577563536166246753849129903435292099006322429129472046293804737179881931358857854530161364101096080874280473499049599 : Int) = (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * 139459459199 * 54122234791114254679722489811987497123309038695687405491752971780476224598108496543574100090325432951694561622693112563882573792729601 := rfl
  have hBridge31 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) = N3.frac (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367) (7547857594610096688254053380577563536166246753849129903435292099006322429129472046293804737179881931358857854530161364101096080874280473499049599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139459459199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2020505727 : Int) * (2020505727 : Int) * (19448940760077545721601 : Int) = (4082443392839798529 : Int) * 139459459199 * 139459459199 := rfl
  have hBridge36 : (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) = N3.frac (4082443392839798529) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G014082P01LogY ^ 2) = (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogY) := pow_two q11EdgeS001G014082P01LogY
  have hBridge38 : (q11EdgeS001G014082P01LogY ^ 2) = N3.frac (4082443392839798529) (19448940760077545721601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19448940760077545721601 - (4082443392839798529 : Int) * 1) * (19448940760077545721601 : Int) = (19444858316684705923072 : Int) * 1 * 19448940760077545721601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2)) = N3.frac (19444858316684705923072) (19448940760077545721601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7547857594610096688254053380577563536166246753849129903435292099006322429129472046293804737179881931358857854530161364101096080874280473499049599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19448940760077545721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7546273256329296205981863348949003427532765428191722583334240960611986683394337185843367332092007991104617914638889639913672558695721180308963328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19444858316684705923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * 19448940760077545721601 * (7546273256329296205981863348949003427532765428191722583334240960611986683394337185843367332092007991104617914638889639913672558695721180308963328 : Int) = (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * 7547857594610096688254053380577563536166246753849129903435292099006322429129472046293804737179881931358857854530161364101096080874280473499049599 * (19444858316684705923072 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))) = N3.frac (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367) (7546273256329296205981863348949003427532765428191722583334240960611986683394337185843367332092007991104617914638889639913672558695721180308963328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7546273256329296205981863348949003427532765428191722583334240960611986683394337185843367332092007991104617914638889639913672558695721180308963328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * (3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 : Int) = (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * 1 * 7546273256329296205981863348949003427532765428191722583334240960611986683394337185843367332092007991104617914638889639913672558695721180308963328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2)))) = N3.frac (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367) (3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G014082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G014082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G014082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G014082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1131839719409 : Int) * 68719476736 - (70739982463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G014082P01LogUp - q11EdgeS001G014082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131839719408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70739982463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1131839719408 : Int) = (1 : Int) * 1099511627776 * (70739982463 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G014082P01LogUp - q11EdgeS001G014082P01LogDown) / q11EdgeS001G014082P01LogDown) = N3.frac (1) (1131839719408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4329731528935802469850556561088407994983174927160075997052388224410356318770014798444112605913868315352077569286190496358888 : Int) * 3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 - (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * 149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615) * (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) = (42095508064719663054586831110780734358075625185622106223612659423069843870346729235719061591116056923583440440666616203844331527923023807245820673 : Int) * 149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 * 3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) = N3.frac (42095508064719663054586831110780734358075625185622106223612659423069843870346729235719061591116056923583440440666616203844331527923023807245820673) (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G014082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((42095508064719663054586831110780734358075625185622106223612659423069843870346729235719061591116056923583440440666616203844331527923023807245820673 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640) * (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 : Int) = (196066527379813554583825146516906883330783515266233831979271322735566409472024124926901233789465622998414928228967867452602188574330501220857598623432256123242801 : Int) * 1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogK : Rat) * L2.lo)) = N3.frac (196066527379813554583825146516906883330783515266233831979271322735566409472024124926901233789465622998414928228967867452602188574330501220857598623432256123242801) (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4329731528935802469850556561088407994983174927160075997052388224410356318770014798444112605913868315352077569286190496358888 : Int) * 3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 + (9353649993384774482089927832448182936610397420687988573775038559473436826461552690963221646510272917759858984943699402367 : Int) * 149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615) * (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) = (42095508064719663054594033421275640634426834430053091324473849429083773621548536015409856137472432319155482121334429113991006619341430455785643263 : Int) * 149413030240177505879309591381912486176168194864302322701027629240830829921306635894349826724909897780008859538993947257711615 * 3773136628164648102990931674474501713766382714095861291667120480305993341697168592921683666046003995552308957319444819956836279347860590154481664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) = N3.frac (42095508064719663054594033421275640634426834430053091324473849429083773621548536015409856137472432319155482121334429113991006619341430455785643263) (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131839719408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((42095508064719663054594033421275640634426834430053091324473849429083773621548536015409856137472432319155482121334429113991006619341430455785643263 : Int) * 1131839719408 + (1 : Int) * 1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640) * (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) = (42095508066003111211549676247248605470515709578174480307548916696799277727912099460170956646980456753088991720358111222611479899769070996234329343 : Int) * 1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 * 1131839719408 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogUp - q11EdgeS001G014082P01LogDown) / q11EdgeS001G014082P01LogDown)) = N3.frac (42095508066003111211549676247248605470515709578174480307548916696799277727912099460170956646980456753088991720358111222611479899769070996234329343) (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G014082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((42095508066003111211549676247248605470515709578174480307548916696799277727912099460170956646980456753088991720358111222611479899769070996234329343 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640) * (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 : Int) = (196066527379935953738475659244659058676370587808605366365289729790809257587196420782832278361244036737243134072182562247766528237738973253438477129625212347152079 : Int) * 1452657601843389519651508694672683159800057344926906597291841384917807436553409908274848211427711538287638948567986255683381967548926327209475440640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogUp - q11EdgeS001G014082P01LogDown) / q11EdgeS001G014082P01LogDown)) + ((q11EdgeS001G014082P01LogK : Rat) * L2.hi)) = N3.frac (196066527379935953738475659244659058676370587808605366365289729790809257587196420782832278361244036737243134072182562247766528237738973253438477129625212347152079) (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556108717311 : Int) * 138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 ≤ (196066527379813554583825146516906883330783515266233831979271322735566409472024124926901233789465622998414928228967867452602188574330501220857598623432256123242801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109844563184622553816395717147414701632272829911740967655182705118229445843921487944304289766799621635878409536771968351823197385486670733352786130835395183640576 rfl
  have hInt114 : (196066527379813554583825146516906883330783515266233831979271322735566409472024124926901233789465622998414928228967867452602188574330501220857598623432256123242801 : Int) * 1099511627776 < ((1556108717311 : Int)+1) * 138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28691661356411145186014093364430234719508761973530733899291303910949882745843098339841848560580705425549560259216711122376285298546372861911213869164604816359423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogK : Rat) * L2.lo))) = N3.frac (1556108717311) 1099511627776 := root129_rdn_cert (1556108717311 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556108717313 : Int)-1) * 138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 < (196066527379935953738475659244659058676370587808605366365289729790809257587196420782832278361244036737243134072182562247766528237738973253438477129625212347152079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105887632411780464497786150386987234686011742164324742909335382184474656507958902788250712597622036069034158614961285620032743633426659854397380626835979112546303 rfl
  have hInt118 : (196066527379935953738475659244659058676370587808605366365289729790809257587196420782832278361244036737243134072182562247766528237738973253438477129625212347152079 : Int) * 1099511627776 ≤ (1556108717313 : Int) * 138536224541033699002409810511844936351781591885271701554474009029179328589764586284146138327380327061427969795988679474199482684033043595264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32648592129253234504623660124857701665769849720946958645138626844704672081805683495895425729758290992393811181027393854166739050606383740866619373164020887453696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogUp - q11EdgeS001G014082P01LogDown) / q11EdgeS001G014082P01LogDown)) + ((q11EdgeS001G014082P01LogK : Rat) * L2.hi))) = N3.frac (1556108717313) 1099511627776 := root129_rup_cert (1556108717313 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G014082P01LogPositive.lo = N3.frac (1556108717311) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G014082P01LogPositive.hi = N3.frac (1556108717313) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556108717311 : Int) * 1099511627776 = (1556108717311 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogK : Rat) * L2.lo))) = q11EdgeS001G014082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556108717313 : Int) * 1099511627776 = (1556108717313 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P01LogY * q11EdgeS001G014082P01LogP6) / ((1 : Rat) - (q11EdgeS001G014082P01LogY ^ 2))))) + ((q11EdgeS001G014082P01LogUp - q11EdgeS001G014082P01LogDown) / q11EdgeS001G014082P01LogDown)) + ((q11EdgeS001G014082P01LogK : Rat) * L2.hi))) = q11EdgeS001G014082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G014082P01LogValue : QI := ⟨((1556108717311 : Rat) / 1099511627776), ((1556108717313 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P01LogValue_exact : logI q11EdgeS001G014082P01LogArgument = q11EdgeS001G014082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P01LogArgument q11EdgeS001G014082P01LogK q11EdgeS001G014082P01LogPositive q11EdgeS001G014082P01LogValue q11EdgeS001G014082P01LogK_exact q11EdgeS001G014082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01LogArgument = N3.frac (161407338521027839569984540523531144849) (39199288218334898470475471584506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39199288218334898470475471584506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39199288218334898470475471584506249999 rfl
  have hInt7 : (0 : Int) * 39199288218334898470475471584506250000 < (161407338521027839569984540523531144849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161407338521027839569984540523531144848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P01LogPositive.lo = N3.frac (1556108717311) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082P01LogPositive.hi = N3.frac (1556108717313) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082P01LogValue.lo = N3.frac (1556108717311) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082P01LogValue.hi = N3.frac (1556108717313) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1556108717311 : Int) * 1099511627776 = (1556108717311 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082P01LogPositive.lo = q11EdgeS001G014082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1556108717313 : Int) * 1099511627776 = (1556108717313 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082P01LogPositive.hi = q11EdgeS001G014082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P01AtanMagnitude : Rat := ((12690507728865475543 : Rat) / 598625178750000000)
def q11EdgeS001G014082P01AtanReduced : Rat := ((598625178750000000 : Rat) / 12690507728865475543)
def q11EdgeS001G014082P01AtanRatio : Rat := ((598625178750000000 : Rat) / 12690507728865475543)
def q11EdgeS001G014082P01AtanDown : Rat := ((6483146289 : Rat) / 137438953472)
def q11EdgeS001G014082P01AtanUp : Rat := ((51865170313 : Rat) / 1099511627776)
def q11EdgeS001G014082P01AtanIndex : Nat := 0
theorem q11EdgeS001G014082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P01AtanArgument = q11EdgeS001G014082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P01AtanArgument = N3.frac (12690507728865475543) (598625178750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt5 : (0 : Int) * 598625178750000000 ≤ (12690507728865475543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12690507728865475543 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P01AtanMagnitude = N3.frac (12690507728865475543) (598625178750000000) := rfl
  have hInt8 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12690507728865475543 : Int) * 598625178750000000 = (12690507728865475543 : Int) * 598625178750000000 := rfl
  have hBridge11 : q11EdgeS001G014082P01AtanArgument = q11EdgeS001G014082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P01AtanMagnitude = q11EdgeS001G014082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P01AtanMagnitude = N3.frac (12690507728865475543) (598625178750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt5 : (1 : Int) * 598625178750000000 < (12690507728865475543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12091882550115475542 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 598625178750000000 * (12690507728865475543 : Int) = (598625178750000000 : Int) * 1 * (12690507728865475543 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P01AtanMagnitude) = N3.frac (598625178750000000) (12690507728865475543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P01AtanReduced = N3.frac (598625178750000000) (12690507728865475543) := rfl
  have hInt14 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (598625178750000000 : Int) * 12690507728865475543 = (598625178750000000 : Int) * 12690507728865475543 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P01AtanMagnitude) = q11EdgeS001G014082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P01AtanIndex_exact : atIdx q11EdgeS001G014082P01AtanReduced = q11EdgeS001G014082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P01AtanReduced = N3.frac (598625178750000000) (12690507728865475543) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12690507728865475543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12690507728865475542 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (598625178750000000 : Int) * 8 < (1 : Int) * 12690507728865475543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7901506298865475542 rfl
  have hBridge13 : q11EdgeS001G014082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P01AtanIndex]
theorem q11EdgeS001G014082P01AtanRatio_exact : (q11EdgeS001G014082P01AtanReduced - (q11EdgeS001G014082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P01AtanReduced * ((q11EdgeS001G014082P01AtanIndex : Rat) / 4)) = q11EdgeS001G014082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P01AtanReduced = N3.frac (598625178750000000) (12690507728865475543) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((598625178750000000 : Int) * 1 - (0 : Int) * 12690507728865475543) * (12690507728865475543 : Int) = (598625178750000000 : Int) * 12690507728865475543 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P01AtanReduced - ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (598625178750000000) (12690507728865475543) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (598625178750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12690507728865475543 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P01AtanReduced * ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P01AtanReduced * ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (598625178750000000 : Int) * 1 * (12690507728865475543 : Int) = (598625178750000000 : Int) * 12690507728865475543 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P01AtanReduced - ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P01AtanReduced * ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (598625178750000000) (12690507728865475543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P01AtanRatio = N3.frac (598625178750000000) (12690507728865475543) := rfl
  have hInt35 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12690507728865475543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (598625178750000000 : Int) * 12690507728865475543 = (598625178750000000 : Int) * 12690507728865475543 := rfl
  have hBridge38 : ((q11EdgeS001G014082P01AtanReduced - ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P01AtanReduced * ((q11EdgeS001G014082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P01AtanDown_exact : rdn q11EdgeS001G014082P01AtanRatio = q11EdgeS001G014082P01AtanDown := by
  have hBridge1 : q11EdgeS001G014082P01AtanRatio = N3.frac (598625178750000000) (12690507728865475543) := rfl
  have hInt2 : 0 < (12690507728865475543 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51865170312 : Int) * 12690507728865475543 ≤ (598625178750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11751257385434320584 rfl
  have hInt4 : (598625178750000000 : Int) * 1099511627776 < ((51865170312 : Int)+1) * 12690507728865475543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939250343431154958 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P01AtanRatio) = N3.frac (51865170312) 1099511627776 := root129_rdn_cert (51865170312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51865170312 : Int) * 137438953472 = (6483146289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P01AtanRatio) = q11EdgeS001G014082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P01AtanUp_exact : rup q11EdgeS001G014082P01AtanRatio = q11EdgeS001G014082P01AtanUp := by
  have hBridge1 : q11EdgeS001G014082P01AtanRatio = N3.frac (598625178750000000) (12690507728865475543) := rfl
  have hInt2 : 0 < (12690507728865475543 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51865170313 : Int)-1) * 12690507728865475543 < (598625178750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11751257385434320583 rfl
  have hInt4 : (598625178750000000 : Int) * 1099511627776 ≤ (51865170313 : Int) * 12690507728865475543 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939250343431154959 rfl
  have hBridge5 : (rup q11EdgeS001G014082P01AtanRatio) = N3.frac (51865170313) 1099511627776 := root129_rup_cert (51865170313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P01AtanUp = N3.frac (51865170313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51865170313 : Int) * 1099511627776 = (51865170313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P01AtanRatio) = q11EdgeS001G014082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P01AtanH0 : Rat := ((925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G014082P01AtanH1 : Rat := ((48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G014082P01AtanH2 : Rat := ((518155550707229103248489539577724725807362477700608681885295023888253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G014082P01AtanH3 : Rat := ((3918150866593420978760182752858010733040183111 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G014082P01AtanH4 : Rat := ((207405844574023219158935 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G014082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P01AtanP1 : Rat := ((42031185804574471521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G014082P01AtanP2 : Rat := ((1766620580138662564892844993296440053441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G014082P01AtanP3 : Rat := ((74253157849993271560772535137973560203242601272949572553761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G014082P01AtanP4 : Rat := ((3120948274169464681649798226717568527137607393379372249414775247110102935940481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G014082P01AtanP5 : Rat := ((131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G014082P01AtanP6 : Rat := ((5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G014082P01AtanH6_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 6 0 = q11EdgeS001G014082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P01AtanH5_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 5 1 = q11EdgeS001G014082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-42031185804574471521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH6)) = q11EdgeS001G014082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P01AtanDown ^ 2) 5 0 q11EdgeS001G014082P01AtanH6 q11EdgeS001G014082P01AtanH5 q11EdgeS001G014082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dcef29c562db816d : q11EdgeS001G014082P01AtanH4 = N3.frac (207405844574023219158935) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanH4_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 4 2 = q11EdgeS001G014082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH4 = N3.frac (207405844574023219158935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dcef29c562db816d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42031185804574471521 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-42031185804574471521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH5) = N3.frac (-42031185804574471521) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-42031185804574471521 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207405844574023219158935 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH5)) = N3.frac (207405844574023219158935) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207405844574023219158935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207405844574023219158935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH5)) = q11EdgeS001G014082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P01AtanDown ^ 2) 4 1 q11EdgeS001G014082P01AtanH5 q11EdgeS001G014082P01AtanH4 q11EdgeS001G014082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10d66f016fc9fae1 : q11EdgeS001G014082P01AtanH3 = N3.frac (3918150866593420978760182752858010733040183111) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanH3_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 3 3 = q11EdgeS001G014082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH3 = N3.frac (3918150866593420978760182752858010733040183111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_10d66f016fc9fae1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P01AtanH4 = N3.frac (207405844574023219158935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dcef29c562db816d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42031185804574471521 : Int) * (207405844574023219158935 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-968612621138384878586237589728698858910015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH4) = N3.frac (-968612621138384878586237589728698858910015) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-968612621138384878586237589728698858910015 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3918150866593420978760182752858010733040183111 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH4)) = N3.frac (3918150866593420978760182752858010733040183111) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3918150866593420978760182752858010733040183111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3918150866593420978760182752858010733040183111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH4)) = q11EdgeS001G014082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P01AtanDown ^ 2) 3 2 q11EdgeS001G014082P01AtanH4 q11EdgeS001G014082P01AtanH3 q11EdgeS001G014082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48aa85857b190c00 : q11EdgeS001G014082P01AtanH2 = N3.frac (518155550707229103248489539577724725807362477700608681885295023888253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanH2_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 2 4 = q11EdgeS001G014082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH2 = N3.frac (518155550707229103248489539577724725807362477700608681885295023888253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_48aa85857b190c00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P01AtanH3 = N3.frac (3918150866593420978760182752858010733040183111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_10d66f016fc9fae1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-42031185804574471521 : Int) * (3918150866593420978760182752858010733040183111 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-164684527084142559770100169480632932030510486659467675189894681831 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH3) = N3.frac (-164684527084142559770100169480632932030510486659467675189894681831) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-164684527084142559770100169480632932030510486659467675189894681831 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518155550707229103248489539577724725807362477700608681885295023888253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH3)) = N3.frac (518155550707229103248489539577724725807362477700608681885295023888253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518155550707229103248489539577724725807362477700608681885295023888253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518155550707229103248489539577724725807362477700608681885295023888253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH3)) = q11EdgeS001G014082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P01AtanDown ^ 2) 2 3 q11EdgeS001G014082P01AtanH3 q11EdgeS001G014082P01AtanH2 q11EdgeS001G014082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b1e33769a8e76f89 : q11EdgeS001G014082P01AtanH1 = N3.frac (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanH1_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 1 5 = q11EdgeS001G014082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH1 = N3.frac (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b1e33769a8e76f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P01AtanH2 = N3.frac (518155550707229103248489539577724725807362477700608681885295023888253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_48aa85857b190c00
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-42031185804574471521 : Int) * (518155550707229103248489539577724725807362477700608681885295023888253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-21778692227447155651962938348980385476728011432365953667779361416512230955867228034942813 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH2) = N3.frac (-21778692227447155651962938348980385476728011432365953667779361416512230955867228034942813) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-21778692227447155651962938348980385476728011432365953667779361416512230955867228034942813 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH2)) = N3.frac (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH2)) = q11EdgeS001G014082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P01AtanDown ^ 2) 1 4 q11EdgeS001G014082P01AtanH2 q11EdgeS001G014082P01AtanH1 q11EdgeS001G014082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b74b8e25d95171b : q11EdgeS001G014082P01AtanH0 = N3.frac (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanH0_exact : hsum (-q11EdgeS001G014082P01AtanDown ^ 2) 0 6 = q11EdgeS001G014082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge8 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (-42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P01AtanH0 = N3.frac (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8b74b8e25d95171b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P01AtanH1 = N3.frac (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b1e33769a8e76f89
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-42031185804574471521 : Int) * (48950842103866229983878585562303720843870774188289493169928791478340263332687687808433170921 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-685820646585996214643678542488424681865528481083486938513886728534979851324246147537223263376908188603279946947 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH1) = N3.frac (-685820646585996214643678542488424681865528481083486938513886728534979851324246147537223263376908188603279946947) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-685820646585996214643678542488424681865528481083486938513886728534979851324246147537223263376908188603279946947 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH1)) = N3.frac (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P01AtanDown ^ 2)) * q11EdgeS001G014082P01AtanH1)) = q11EdgeS001G014082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P01AtanDown ^ 2) 0 5 q11EdgeS001G014082P01AtanH1 q11EdgeS001G014082P01AtanH0 q11EdgeS001G014082P01AtanH1_exact hBridge33
theorem q11EdgeS001G014082P01AtanP0_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e46845bb2ef3e163 : q11EdgeS001G014082P01AtanP1 = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanP1_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP1 = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e46845bb2ef3e163
  have hBridge2 : q11EdgeS001G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge10 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (42031185804574471521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01AtanP0 * (q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42031185804574471521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (42031185804574471521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P01AtanP0 * (q11EdgeS001G014082P01AtanDown ^ 2)) = q11EdgeS001G014082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01AtanDown ^ 2) 0 q11EdgeS001G014082P01AtanP0 q11EdgeS001G014082P01AtanP1 q11EdgeS001G014082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48802fdc69ec5ad1 : q11EdgeS001G014082P01AtanP2 = N3.frac (1766620580138662564892844993296440053441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanP2_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP2 = N3.frac (1766620580138662564892844993296440053441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_48802fdc69ec5ad1
  have hBridge2 : q11EdgeS001G014082P01AtanP1 = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e46845bb2ef3e163
  have hBridge3 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge10 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42031185804574471521 : Int) * (42031185804574471521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1766620580138662564892844993296440053441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01AtanP1 * (q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (1766620580138662564892844993296440053441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1766620580138662564892844993296440053441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1766620580138662564892844993296440053441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P01AtanP1 * (q11EdgeS001G014082P01AtanDown ^ 2)) = q11EdgeS001G014082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01AtanDown ^ 2) 1 q11EdgeS001G014082P01AtanP1 q11EdgeS001G014082P01AtanP2 q11EdgeS001G014082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f31d1b94c885898 : q11EdgeS001G014082P01AtanP3 = N3.frac (74253157849993271560772535137973560203242601272949572553761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanP3_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP3 = N3.frac (74253157849993271560772535137973560203242601272949572553761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6f31d1b94c885898
  have hBridge2 : q11EdgeS001G014082P01AtanP2 = N3.frac (1766620580138662564892844993296440053441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_48802fdc69ec5ad1
  have hBridge3 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge10 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1766620580138662564892844993296440053441 : Int) * (42031185804574471521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (74253157849993271560772535137973560203242601272949572553761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01AtanP2 * (q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (74253157849993271560772535137973560203242601272949572553761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74253157849993271560772535137973560203242601272949572553761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (74253157849993271560772535137973560203242601272949572553761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P01AtanP2 * (q11EdgeS001G014082P01AtanDown ^ 2)) = q11EdgeS001G014082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01AtanDown ^ 2) 2 q11EdgeS001G014082P01AtanP2 q11EdgeS001G014082P01AtanP3 q11EdgeS001G014082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed72244db92ceaff : q11EdgeS001G014082P01AtanP4 = N3.frac (3120948274169464681649798226717568527137607393379372249414775247110102935940481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanP4_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP4 = N3.frac (3120948274169464681649798226717568527137607393379372249414775247110102935940481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ed72244db92ceaff
  have hBridge2 : q11EdgeS001G014082P01AtanP3 = N3.frac (74253157849993271560772535137973560203242601272949572553761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6f31d1b94c885898
  have hBridge3 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge10 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74253157849993271560772535137973560203242601272949572553761 : Int) * (42031185804574471521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3120948274169464681649798226717568527137607393379372249414775247110102935940481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01AtanP3 * (q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (3120948274169464681649798226717568527137607393379372249414775247110102935940481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3120948274169464681649798226717568527137607393379372249414775247110102935940481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3120948274169464681649798226717568527137607393379372249414775247110102935940481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P01AtanP3 * (q11EdgeS001G014082P01AtanDown ^ 2)) = q11EdgeS001G014082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01AtanDown ^ 2) 3 q11EdgeS001G014082P01AtanP3 q11EdgeS001G014082P01AtanP4 q11EdgeS001G014082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a360f61c35dcf04 : q11EdgeS001G014082P01AtanP5 = N3.frac (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanP5_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP5 = N3.frac (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9a360f61c35dcf04
  have hBridge2 : q11EdgeS001G014082P01AtanP4 = N3.frac (3120948274169464681649798226717568527137607393379372249414775247110102935940481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ed72244db92ceaff
  have hBridge3 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge10 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3120948274169464681649798226717568527137607393379372249414775247110102935940481 : Int) * (42031185804574471521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01AtanP4 * (q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P01AtanP4 * (q11EdgeS001G014082P01AtanDown ^ 2)) = q11EdgeS001G014082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01AtanDown ^ 2) 4 q11EdgeS001G014082P01AtanP4 q11EdgeS001G014082P01AtanP5 q11EdgeS001G014082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_058f9cd599a6339c : q11EdgeS001G014082P01AtanP6 = N3.frac (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanP6_exact : (q11EdgeS001G014082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P01AtanP6 = N3.frac (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_058f9cd599a6339c
  have hBridge2 : q11EdgeS001G014082P01AtanP5 = N3.frac (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9a360f61c35dcf04
  have hBridge3 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6483146289 : Int) * (6483146289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (42031185804574471521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P01AtanDown ^ 2) = (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanDown) := pow_two q11EdgeS001G014082P01AtanDown
  have hBridge10 : (q11EdgeS001G014082P01AtanDown ^ 2) = N3.frac (42031185804574471521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131177156798082799719662835913698980171868937056338985571609341980331247842160758084208017685541601 : Int) * (42031185804574471521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P01AtanP5 * (q11EdgeS001G014082P01AtanDown ^ 2)) = N3.frac (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P01AtanP5 * (q11EdgeS001G014082P01AtanDown ^ 2)) = q11EdgeS001G014082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P01AtanDown ^ 2) 5 q11EdgeS001G014082P01AtanP5 q11EdgeS001G014082P01AtanP6 q11EdgeS001G014082P01AtanP5_exact hBridge19
def q11EdgeS001G014082P01AtanSeries : QI := ⟨((1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Rat) / (5005 * 2 ^ 481)), ((1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G014082P01AtanShifted : QI := ⟨((1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Rat) / (5005 * 2 ^ 481)), ((1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G014082P01AtanPositive : QI := ⟨((908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571 : Rat) / (95462799072265625 * 2 ^ 481)), ((908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G014082P01AtanValue : QI := ⟨((1675282073201 : Rat) / 1099511627776), ((1675282073203 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_636b005ab7261e94 : q11EdgeS001G014082P01AtanSeries.lo = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f09ef388c7386811 : q11EdgeS001G014082P01AtanSeries.hi = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanSeries_exact : atser q11EdgeS001G014082P01AtanRatio = q11EdgeS001G014082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P01AtanRatio q11EdgeS001G014082P01AtanDown q11EdgeS001G014082P01AtanUp q11EdgeS001G014082P01AtanH0 q11EdgeS001G014082P01AtanP6 q11EdgeS001G014082P01AtanSeries
    q11EdgeS001G014082P01AtanDown_exact q11EdgeS001G014082P01AtanUp_exact q11EdgeS001G014082P01AtanH0_exact q11EdgeS001G014082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01AtanDown = N3.frac (6483146289) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G014082P01AtanUp = N3.frac (51865170313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P01AtanH0 = N3.frac (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8b74b8e25d95171b
  have hBridge7 : q11EdgeS001G014082P01AtanP6 = N3.frac (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_058f9cd599a6339c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6483146289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6483146289 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6483146289 : Int) * (925203607186170015548505151935739804990723559600532538889128505888323106209858986603591469859834305294706764991293 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (5998230332498431868426363475269572683195193124849062851922801655393996594457400144212374751893840126526271214796496330261677 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanH0) = N3.frac (5998230332498431868426363475269572683195193124849062851922801655393996594457400144212374751893840126526271214796496330261677) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6483146289 : Int) * (5513531450696017406779917884361139027483651225226447108252595719810399464626282931906556328150665102002840187235245121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) = N3.frac (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) / (13 : Rat)) = N3.frac (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5998230332498431868426363475269572683195193124849062851922801655393996594457400144212374751893840126526271214796496330261677 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanH0) - ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) / (13 : Rat))) = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5998230332498431868426363475269572683195193124849062851922801655393996594457400144212374751893840126526271214796496330261677 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (35745030963864671717844628071720649621843702448997143754522597215506075072699472961854030353619450688931519827334244576216505969 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1472943777693577411922514406669258194780469401639023169226713338013668477224171151112189017397828892027419790589729082788937046277710275929099864049 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanH0) + ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) / (13 : Rat))) = N3.frac (1472943777693577411922514406669258194780469401639023169226713338013668477224171151112189017397828892027419790589729082788937046277710275929099864049) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51865170313 : Int) * 137438953472 - (6483146289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G014082P01AtanUp - q11EdgeS001G014082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1472943777693577411922514406669258194780469401639023169226713338013668477224171151112189017397828892027419790589729082788937046277710275929099864049 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanH0) + ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P01AtanUp - q11EdgeS001G014082P01AtanDown)) = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P01AtanSeries.lo = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_636b005ab7261e94
  have hBridge52 : q11EdgeS001G014082P01AtanSeries.hi = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f09ef388c7386811
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanH0) - ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) / (13 : Rat))) = q11EdgeS001G014082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanH0) + ((q11EdgeS001G014082P01AtanDown * q11EdgeS001G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P01AtanUp - q11EdgeS001G014082P01AtanDown)) = q11EdgeS001G014082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3382d15adbfa548a : q11EdgeS001G014082P01AtanShifted.lo = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6722e7e99ce75fa : q11EdgeS001G014082P01AtanShifted.hi = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanShifted_exact : atanS q11EdgeS001G014082P01AtanReduced = q11EdgeS001G014082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P01AtanReduced q11EdgeS001G014082P01AtanRatio q11EdgeS001G014082P01AtanIndex q11EdgeS001G014082P01AtanSeries q11EdgeS001G014082P01AtanShifted
    q11EdgeS001G014082P01AtanIndex_exact q11EdgeS001G014082P01AtanRatio_exact q11EdgeS001G014082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01AtanSeries.lo = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_636b005ab7261e94
  have hBridge5 : q11EdgeS001G014082P01AtanSeries.hi = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f09ef388c7386811
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P01AtanSeries.lo) = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P01AtanSeries.hi) = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P01AtanShifted.lo = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3382d15adbfa548a
  have hBridge17 : q11EdgeS001G014082P01AtanShifted.hi = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f6722e7e99ce75fa
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P01AtanSeries.lo) = q11EdgeS001G014082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P01AtanSeries.hi) = q11EdgeS001G014082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_89b18ab70903aa11 : q11EdgeS001G014082P01AtanPositive.lo = N3.frac (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40b1a39e9bba8f90 : q11EdgeS001G014082P01AtanPositive.hi = N3.frac (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P01AtanPositive_exact : atanP q11EdgeS001G014082P01AtanMagnitude = q11EdgeS001G014082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P01AtanMagnitude q11EdgeS001G014082P01AtanReduced q11EdgeS001G014082P01AtanShifted q11EdgeS001G014082P01AtanPositive
    q11EdgeS001G014082P01AtanReduced_exact q11EdgeS001G014082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01AtanMagnitude = N3.frac (12690507728865475543) (598625178750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt7 : (1 : Int) * 598625178750000000 < (12690507728865475543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12091882550115475542 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P01AtanShifted.lo = N3.frac (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3382d15adbfa548a
  have hBridge24 : q11EdgeS001G014082P01AtanShifted.hi = N3.frac (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f6722e7e99ce75fa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1472943777721997941727979347975503238987340203939335473994213548105143933840570367026310553384138159283844686258726086075182063625814500000593741809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P01AtanShifted.hi) = N3.frac (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1472943777693577384398840564493460972040105786414122960407062452285867786241771295172511211419234711399816418302752052311666779230341952242390267919 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P01AtanShifted.lo) = N3.frac (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P01AtanPositive.lo = N3.frac (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89b18ab70903aa11
  have hBridge46 : q11EdgeS001G014082P01AtanPositive.hi = N3.frac (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_40b1a39e9bba8f90
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P01AtanShifted.hi) = q11EdgeS001G014082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P01AtanShifted.lo) = q11EdgeS001G014082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P01AtanValue_exact : atanI q11EdgeS001G014082P01AtanArgument = q11EdgeS001G014082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P01AtanArgument q11EdgeS001G014082P01AtanMagnitude q11EdgeS001G014082P01AtanPositive q11EdgeS001G014082P01AtanValue
    q11EdgeS001G014082P01AtanMagnitude_exact q11EdgeS001G014082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01AtanArgument = N3.frac (12690507728865475543) (598625178750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt7 : (0 : Int) * 598625178750000000 ≤ (12690507728865475543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12690507728865475543 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P01AtanPositive.lo = N3.frac (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89b18ab70903aa11
  have hBridge10 : q11EdgeS001G014082P01AtanPositive.hi = N3.frac (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_40b1a39e9bba8f90
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1675282073201 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95620827882641805051988249750313527987532321092219225838240224284825483296602882806367963810953636845211901061683811571814594778386426532793748599329765873156096 rfl
  have hInt13 : (908134538535588829949021103154565364456416122879425322130767579932360904287950979442226714674021650432224580250701450310090580471009815021551573487506929221671571 : Int) * 1099511627776 < ((1675282073201 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 500400881343262320850755819734961639869513184585506780099339143655123001230715191561236560642506191175072133295869294644300102421428860788601451400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P01AtanPositive.lo) = N3.frac (1675282073201) 1099511627776 := root129_rdn_cert (1675282073201 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1675282073203 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95621408372582258222601234277506778473258299726562856985634825508818369596904714643654624164503673247226496564404333172727973420916929767442627045711621990121471 rfl
  have hInt17 : (908134538536130909063656233053120312846001300470298286745442499687527109764698489926598838344462948290864289502378044222597916559154097347947002051058801068434797 : Int) * 1099511627776 ≤ (1675282073203 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 500400300853321867680142835207768389383787205951163148951944542431130114930413359723949900288956154773057537793148773043386723778898357553952572954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G014082P01AtanPositive.hi) = N3.frac (1675282073203) 1099511627776 := root129_rup_cert (1675282073203 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P01AtanValue.lo = N3.frac (1675282073201) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082P01AtanValue.hi = N3.frac (1675282073203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675282073201 : Int) * 1099511627776 = (1675282073201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P01AtanPositive.lo) = q11EdgeS001G014082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675282073203 : Int) * 1099511627776 = (1675282073203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P01AtanPositive.hi) = q11EdgeS001G014082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P01 : EV := ⟨⟨((-491394762557 : Rat) / 1099511627776), ((-245697381277 : Rat) / 549755813888)⟩, ⟨((1556108717311 : Rat) / 2199023255552), ((1556108717313 : Rat) / 2199023255552)⟩, ⟨((1675282073201 : Rat) / 1099511627776), ((1675282073203 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082P01AtU_exact : edge q11EdgeS001G014082P01U q11EdgeS001G014082Y = q11EdgeS001G014082P01 := by
  refine q11Edge082_exact q11EdgeS001G014082P01U q11EdgeS001G014082Y q11EdgeS001G014082P01LogArgument q11EdgeS001G014082P01AtanArgument q11EdgeS001G014082P01LogValue q11EdgeS001G014082P01AtanValue q11EdgeS001G014082P01
    q11EdgeS001G014082P01LogArgument_exact q11EdgeS001G014082P01AtanArgument_exact q11EdgeS001G014082P01LogValue_exact q11EdgeS001G014082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P01U = N3.frac (12690507728865475543) (6260933494163222500) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (6260933494163222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260933494163222499 rfl
  have hInt18 : (0 : Int) * 6260933494163222500 ≤ (12690507728865475543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12690507728865475543 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P01LogValue.lo = N3.frac (1556108717311) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082P01LogValue.hi = N3.frac (1556108717313) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1556108717311 : Int) * (2199023255552 : Int) = (1556108717311 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) = N3.frac (1556108717311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1556108717313 : Int) * (2199023255552 : Int) = (1556108717313 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) = N3.frac (1556108717313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P01AtanValue.lo = N3.frac (1675282073201) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082P01AtanValue.hi = N3.frac (1675282073203) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1556108717311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642914538241 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) - (1 : Rat)) = N3.frac (-642914538241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12690507728865475543 : Int) * (-642914538241 : Int) * (13767938355129368332017336320000 : Int) = (-8158911916547388835534723739863 : Int) * 6260933494163222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) - (1 : Rat))) = N3.frac (-8158911916547388835534723739863) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1675282073201 : Int) * (86049614719558552075108352 : Int) = (12535825381582740120984375 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.lo) = N3.frac (12535825381582740120984375) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8158911916547388835534723739863 : Int) * 86049614719558552075108352 + (12535825381582740120984375 : Int) * 13767938355129368332017336320000) * (13767938355129368332017336320000 : Int) = (-6153179855494150416177223739863 : Int) * 13767938355129368332017336320000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.lo)) = N3.frac (-6153179855494150416177223739863) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1556108717313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642914538239 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) - (1 : Rat)) = N3.frac (-642914538239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12690507728865475543 : Int) * (-642914538239 : Int) * (13767938355129368332017336320000 : Int) = (-8158911916522007820076992788777 : Int) * 6260933494163222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) - (1 : Rat))) = N3.frac (-8158911916522007820076992788777) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1675282073203 : Int) * (86049614719558552075108352 : Int) = (12535825381597705750453125 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.hi) = N3.frac (12535825381597705750453125) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8158911916522007820076992788777 : Int) * 86049614719558552075108352 + (12535825381597705750453125 : Int) * 13767938355129368332017336320000) * (13767938355129368332017336320000 : Int) = (-6153179855466374900004492788777 : Int) * 13767938355129368332017336320000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.hi)) = N3.frac (-6153179855466374900004492788777) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13767938355129368332017336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-491394762557 : Int) * 13767938355129368332017336320000 ≤ (-6153179855494150416177223739863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5343313591847004260694661005312 rfl
  have hInt80 : (-6153179855494150416177223739863 : Int) * 1099511627776 < ((-491394762557 : Int)+1) * 13767938355129368332017336320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8424624763282364071322675314687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.lo))) = N3.frac (-491394762557) 1099511627776 := root129_rdn_cert (-491394762557 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13767938355129368332017336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-491394762554 : Int)-1) * 13767938355129368332017336320000 < (-6153179855466374900004492788777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8346939880986289208524483330047 rfl
  have hInt84 : (-6153179855466374900004492788777 : Int) * 1099511627776 ≤ (-491394762554 : Int) * 13767938355129368332017336320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5420998474143079123492852989952 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.hi))) = N3.frac (-491394762554) 1099511627776 := root129_rup_cert (-491394762554 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P01.g.lo = N3.frac (-491394762557) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-491394762557 : Int) * 1099511627776 = (-491394762557 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.lo))) = q11EdgeS001G014082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P01.g.hi = N3.frac (-245697381277) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-491394762554 : Int) * 549755813888 = (-245697381277 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P01AtanValue.hi))) = q11EdgeS001G014082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P01.l.lo = N3.frac (1556108717311) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1556108717311 : Int) * 2199023255552 = (1556108717311 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.lo) = q11EdgeS001G014082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P01.l.hi = N3.frac (1556108717313) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1556108717313 : Int) * 2199023255552 = (1556108717313 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P01LogValue.hi) = q11EdgeS001G014082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P01.a.lo = N3.frac (1675282073201) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1675282073201 : Int) * 1099511627776 = (1675282073201 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082P01AtanValue.lo = q11EdgeS001G014082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P01.a.hi = N3.frac (1675282073203) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1675282073203 : Int) * 1099511627776 = (1675282073203 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082P01AtanValue.hi = q11EdgeS001G014082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P01_exact : edge (q11EdgeS001G014082X - pinnedEdge 1) q11EdgeS001G014082Y = q11EdgeS001G014082P01 := by
  rw [q11EdgeS001G014082P01U_exact]
  exact q11EdgeS001G014082P01AtU_exact

end Li2Lean.P0.Q11Data
end
