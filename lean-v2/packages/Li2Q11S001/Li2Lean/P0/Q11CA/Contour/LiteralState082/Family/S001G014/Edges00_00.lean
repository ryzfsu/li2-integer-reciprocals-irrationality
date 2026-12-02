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
def q11EdgeS001G014082P00U : Rat := ((26946248831271756711 : Rat) / 12521866988326445000)
def q11EdgeS001G014082P00LogArgument : Rat := ((727533734495348392279524161391973537521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082P00AtanArgument : Rat := ((2994027647919084079 : Rat) / 133027817500000000)
theorem q11EdgeS001G014082P00U_exact : q11EdgeS001G014082X - pinnedEdge 0 = q11EdgeS001G014082P00U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (8 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (26946248831271756711 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 0) = N3.frac (26946248831271756711) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P00U = N3.frac (26946248831271756711) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26946248831271756711 : Int) * 12521866988326445000 = (26946248831271756711 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 0) = q11EdgeS001G014082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P00LogArgument_exact : q11EdgeS001G014082P00U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P00LogArgument := by
  have hBridge1 : q11EdgeS001G014082P00U = N3.frac (26946248831271756711) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26946248831271756711 : Int) * (26946248831271756711 : Int) * (156797152873339593881901886338025000000 : Int) = (726100326076814514473274161391973537521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082P00U * q11EdgeS001G014082P00U) = N3.frac (726100326076814514473274161391973537521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00U ^ 2) = (q11EdgeS001G014082P00U * q11EdgeS001G014082P00U) := pow_two q11EdgeS001G014082P00U
  have hBridge8 : (q11EdgeS001G014082P00U ^ 2) = N3.frac (726100326076814514473274161391973537521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((726100326076814514473274161391973537521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (727533734495348392279524161391973537521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P00U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (727533734495348392279524161391973537521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P00LogArgument = N3.frac (727533734495348392279524161391973537521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (727533734495348392279524161391973537521 : Int) * 156797152873339593881901886338025000000 = (727533734495348392279524161391973537521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P00U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P00AtanArgument_exact : q11EdgeS001G014082P00U / q11EdgeS001G014082Y = q11EdgeS001G014082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P00U = N3.frac (26946248831271756711) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133027817500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26946248831271756711 : Int) * 2504373397665289 * (133027817500000000 : Int) = (2994027647919084079 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P00U / q11EdgeS001G014082Y) = N3.frac (2994027647919084079) (133027817500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P00AtanArgument = N3.frac (2994027647919084079) (133027817500000000) := rfl
  have hInt10 : (133027817500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (133027817500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2994027647919084079 : Int) * 133027817500000000 = (2994027647919084079 : Int) * 133027817500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P00U / q11EdgeS001G014082Y) = q11EdgeS001G014082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P00LogK : Int := 2
def q11EdgeS001G014082P00LogDown : Rat := ((622765931 : Rat) / 536870912)
def q11EdgeS001G014082P00LogUp : Rat := ((1275424626689 : Rat) / 1099511627776)
def q11EdgeS001G014082P00LogY : Rat := ((85895019 : Rat) / 1159636843)
theorem q11EdgeS001G014082P00LogK_exact : logRed q11EdgeS001G014082P00LogArgument = q11EdgeS001G014082P00LogK := by
  have hBridge1 : q11EdgeS001G014082P00LogArgument = N3.frac (727533734495348392279524161391973537521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (43712206582762951120746387297135164881 : Int) * 727533734495348392279524161391973537521 + (-202823229347023626881645822516344717007 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P00LogArgument.num = (727533734495348392279524161391973537521 : Int) ∧ q11EdgeS001G014082P00LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (43712206582762951120746387297135164881) (-202823229347023626881645822516344717007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 727533734495348392279524161391973537521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (727533734495348392279524161391973537521 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 727533734495348392279524161391973537521 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (727533734495348392279524161391973537521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (727533734495348392279524161391973537521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P00LogArgument / pow2z (3 : Int)) = N3.frac (727533734495348392279524161391973537521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1254377222986716751055215090704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254377222986716751055215090704199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (727533734495348392279524161391973537521 : Int) * 3 ≤ (4 : Int) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2834907688460821827382287878640879387437 rfl
  have hBridge42 : (q11EdgeS001G014082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1254377222986716751055215090704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254377222986716751055215090704199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (727533734495348392279524161391973537521 : Int) * 3 < (2 : Int) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326153242487388325271857697232479387436 rfl
  have hBridge46 : (q11EdgeS001G014082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 727533734495348392279524161391973537521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G014082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS001G014082P00LogDown_exact : rdn (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK) = q11EdgeS001G014082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogArgument = N3.frac (727533734495348392279524161391973537521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727533734495348392279524161391973537521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (727533734495348392279524161391973537521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK) = N3.frac (727533734495348392279524161391973537521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (627188611493358375527607545352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275424626688 : Int) * 627188611493358375527607545352100000000 ≤ (727533734495348392279524161391973537521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51040396787233318335986203986921783296 rfl
  have hInt18 : (727533734495348392279524161391973537521 : Int) * 1099511627776 < ((1275424626688 : Int)+1) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576148214706125057191621341365178216703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK)) = N3.frac (1275424626688) 1099511627776 := root129_rdn_cert (1275424626688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P00LogDown = N3.frac (622765931) (536870912) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275424626688 : Int) * 536870912 = (622765931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK)) = q11EdgeS001G014082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P00LogUp_exact : rup (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK) = q11EdgeS001G014082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogArgument = N3.frac (727533734495348392279524161391973537521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727533734495348392279524161391973537521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (727533734495348392279524161391973537521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK) = N3.frac (727533734495348392279524161391973537521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (627188611493358375527607545352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275424626689 : Int)-1) * 627188611493358375527607545352100000000 < (727533734495348392279524161391973537521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51040396787233318335986203986921783295 rfl
  have hInt18 : (727533734495348392279524161391973537521 : Int) * 1099511627776 ≤ (1275424626689 : Int) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576148214706125057191621341365178216704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK)) = N3.frac (1275424626689) 1099511627776 := root129_rup_cert (1275424626689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P00LogUp = N3.frac (1275424626689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275424626689 : Int) * 1099511627776 = (1275424626689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P00LogArgument / pow2z q11EdgeS001G014082P00LogK)) = q11EdgeS001G014082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P00LogY_exact : logCoordinate q11EdgeS001G014082P00LogDown = q11EdgeS001G014082P00LogY := by
  have hBridge1 : q11EdgeS001G014082P00LogDown = N3.frac (622765931) (536870912) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((622765931 : Int) * 1 - (1 : Int) * 536870912) * (536870912 : Int) = (85895019 : Int) * 536870912 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P00LogDown - (1 : Rat)) = N3.frac (85895019) (536870912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((622765931 : Int) * 1 + (1 : Int) * 536870912) * (536870912 : Int) = (1159636843 : Int) * 536870912 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P00LogDown + (1 : Rat)) = N3.frac (1159636843) (536870912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85895019 : Int) * 536870912 * (1159636843 : Int) = (85895019 : Int) * 536870912 * (1159636843 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P00LogDown - (1 : Rat)) / (q11EdgeS001G014082P00LogDown + (1 : Rat))) = N3.frac (85895019) (1159636843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P00LogDown = ((q11EdgeS001G014082P00LogDown - (1 : Rat)) / (q11EdgeS001G014082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P00LogDown = N3.frac (85895019) (1159636843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt23 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85895019 : Int) * 1159636843 = (85895019 : Int) * 1159636843 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P00LogDown = q11EdgeS001G014082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P00LogH0 : Rat := ((242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524 : Rat) / 241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695)
def q11EdgeS001G014082P00LogH1 : Rat := ((180456126882008728687155697417966360710161687255758454104170437823490461367 : Rat) / 539585143589066171837185654002774664729694853597842646144462283006374636165)
def q11EdgeS001G014082P00LogH2 : Rat := ((26855337267196867239851134272581505498768183252888220064 : Rat) / 133750285930664678356907788930113200850339987502178759695)
def q11EdgeS001G014082P00LogH3 : Rat := ((19977368755055621128657273237261370375 : Rat) / 139244722795158181324362888622682108477)
def q11EdgeS001G014082P00LogH4 : Rat := ((14858735272674166388 : Rat) / 133131003156657658251)
def q11EdgeS001G014082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P00LogP1 : Rat := ((7377954289010361 : Rat) / 1344757607643006649)
def q11EdgeS001G014082P00LogP2 : Rat := ((54434209490726381489776765350321 : Rat) / 1808373023313742614602115436658209201)
def q11EdgeS001G014082P00LogP3 : Rat := ((401613109380993204882482111607562986542563675881 : Rat) / 2431823380557539606489232526002058197278908863675977449)
def q11EdgeS001G014082P00LogP4 : Rat := ((2963083162880286064468861106896583418557722913625397305854803041 : Rat) / 3270212991448885889922337296986513119573908203623288764511892624281058401)
def q11EdgeS001G014082P00LogP5 : Rat := ((21861492130266992667545566954486896982322789465455753159168561649082154463307801 : Rat) / 4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249)
def q11EdgeS001G014082P00LogP6 : Rat := ((161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161 : Rat) / 5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601)
theorem q11EdgeS001G014082P00LogH6_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 6 0 = q11EdgeS001G014082P00LogH6 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P00LogH5_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 5 1 = q11EdgeS001G014082P00LogH5 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377954289010361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1344757607643006649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH6)) = q11EdgeS001G014082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 5 0 q11EdgeS001G014082P00LogH6 q11EdgeS001G014082P00LogH5 q11EdgeS001G014082P00LogH6_exact hBridge32
theorem q11EdgeS001G014082P00LogH4_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 4 2 = q11EdgeS001G014082P00LogH4 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH4 = N3.frac (14858735272674166388) (133131003156657658251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14792333684073073139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377954289010361 : Int) * (1 : Int) * (14792333684073073139 : Int) = (7377954289010361 : Int) * 1344757607643006649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH5) = N3.frac (7377954289010361) (14792333684073073139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14792333684073073139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133131003156657658251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14792333684073073139 + (7377954289010361 : Int) * 9) * (133131003156657658251 : Int) = (14858735272674166388 : Int) * 9 * 14792333684073073139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH5)) = N3.frac (14858735272674166388) (133131003156657658251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133131003156657658251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133131003156657658251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14858735272674166388 : Int) * 133131003156657658251 = (14858735272674166388 : Int) * 133131003156657658251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH5)) = q11EdgeS001G014082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 4 1 q11EdgeS001G014082P00LogH5 q11EdgeS001G014082P00LogH4 q11EdgeS001G014082P00LogH5_exact hBridge32
theorem q11EdgeS001G014082P00LogH3_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 3 3 = q11EdgeS001G014082P00LogH3 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH3 = N3.frac (19977368755055621128657273237261370375) (139244722795158181324362888622682108477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P00LogH4 = N3.frac (14858735272674166388) (133131003156657658251) := rfl
  have hInt19 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133131003156657658251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19892103256451168760623269803240301211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377954289010361 : Int) * (14858735272674166388 : Int) * (19892103256451168760623269803240301211 : Int) = (12180785514921766862000490574438452 : Int) * 1344757607643006649 * 133131003156657658251 := rfl
  have hBridge23 : ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH4) = N3.frac (12180785514921766862000490574438452) (19892103256451168760623269803240301211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19892103256451168760623269803240301211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139244722795158181324362888622682108477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19892103256451168760623269803240301211 + (12180785514921766862000490574438452 : Int) * 7) * (139244722795158181324362888622682108477 : Int) = (19977368755055621128657273237261370375 : Int) * 7 * 19892103256451168760623269803240301211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH4)) = N3.frac (19977368755055621128657273237261370375) (139244722795158181324362888622682108477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139244722795158181324362888622682108477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139244722795158181324362888622682108477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19977368755055621128657273237261370375 : Int) * 139244722795158181324362888622682108477 = (19977368755055621128657273237261370375 : Int) * 139244722795158181324362888622682108477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH4)) = q11EdgeS001G014082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 3 2 q11EdgeS001G014082P00LogH4 q11EdgeS001G014082P00LogH3 q11EdgeS001G014082P00LogH4_exact hBridge32
theorem q11EdgeS001G014082P00LogH2_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 2 4 = q11EdgeS001G014082P00LogH2 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH2 = N3.frac (26855337267196867239851134272581505498768183252888220064) (133750285930664678356907788930113200850339987502178759695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P00LogH3 = N3.frac (19977368755055621128657273237261370375) (139244722795158181324362888622682108477) := rfl
  have hInt19 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139244722795158181324362888622682108477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26750057186132935671381557786022640170067997500435751939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377954289010361 : Int) * (19977368755055621128657273237261370375 : Int) * (26750057186132935671381557786022640170067997500435751939 : Int) = (21056016212786313693915297311773065740037150490493625 : Int) * 1344757607643006649 * 139244722795158181324362888622682108477 := rfl
  have hBridge23 : ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH3) = N3.frac (21056016212786313693915297311773065740037150490493625) (26750057186132935671381557786022640170067997500435751939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26750057186132935671381557786022640170067997500435751939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133750285930664678356907788930113200850339987502178759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26750057186132935671381557786022640170067997500435751939 + (21056016212786313693915297311773065740037150490493625 : Int) * 5) * (133750285930664678356907788930113200850339987502178759695 : Int) = (26855337267196867239851134272581505498768183252888220064 : Int) * 5 * 26750057186132935671381557786022640170067997500435751939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH3)) = N3.frac (26855337267196867239851134272581505498768183252888220064) (133750285930664678356907788930113200850339987502178759695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133750285930664678356907788930113200850339987502178759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133750285930664678356907788930113200850339987502178759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26855337267196867239851134272581505498768183252888220064 : Int) * 133750285930664678356907788930113200850339987502178759695 = (26855337267196867239851134272581505498768183252888220064 : Int) * 133750285930664678356907788930113200850339987502178759695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH3)) = q11EdgeS001G014082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 2 3 q11EdgeS001G014082P00LogH3 q11EdgeS001G014082P00LogH2 q11EdgeS001G014082P00LogH3_exact hBridge32
theorem q11EdgeS001G014082P00LogH1_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 1 5 = q11EdgeS001G014082P00LogH1 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH1 = N3.frac (180456126882008728687155697417966360710161687255758454104170437823490461367) (539585143589066171837185654002774664729694853597842646144462283006374636165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P00LogH2 = N3.frac (26855337267196867239851134272581505498768183252888220064) (133750285930664678356907788930113200850339987502178759695) := rfl
  have hInt19 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133750285930664678356907788930113200850339987502178759695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179861714529688723945728551334258221576564951199280882048154094335458212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377954289010361 : Int) * (26855337267196867239851134272581505498768183252888220064 : Int) * (179861714529688723945728551334258221576564951199280882048154094335458212055 : Int) = (198137450773334913809048694569379711198912018825857352005447829344083104 : Int) * 1344757607643006649 * 133750285930664678356907788930113200850339987502178759695 := rfl
  have hBridge23 : ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH2) = N3.frac (198137450773334913809048694569379711198912018825857352005447829344083104) (179861714529688723945728551334258221576564951199280882048154094335458212055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179861714529688723945728551334258221576564951199280882048154094335458212055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539585143589066171837185654002774664729694853597842646144462283006374636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179861714529688723945728551334258221576564951199280882048154094335458212055 + (198137450773334913809048694569379711198912018825857352005447829344083104 : Int) * 3) * (539585143589066171837185654002774664729694853597842646144462283006374636165 : Int) = (180456126882008728687155697417966360710161687255758454104170437823490461367 : Int) * 3 * 179861714529688723945728551334258221576564951199280882048154094335458212055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH2)) = N3.frac (180456126882008728687155697417966360710161687255758454104170437823490461367) (539585143589066171837185654002774664729694853597842646144462283006374636165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539585143589066171837185654002774664729694853597842646144462283006374636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539585143589066171837185654002774664729694853597842646144462283006374636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180456126882008728687155697417966360710161687255758454104170437823490461367 : Int) * 539585143589066171837185654002774664729694853597842646144462283006374636165 = (180456126882008728687155697417966360710161687255758454104170437823490461367 : Int) * 539585143589066171837185654002774664729694853597842646144462283006374636165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH2)) = q11EdgeS001G014082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 1 4 q11EdgeS001G014082P00LogH2 q11EdgeS001G014082P00LogH1 q11EdgeS001G014082P00LogH2_exact hBridge32
theorem q11EdgeS001G014082P00LogH0_exact : hsum (q11EdgeS001G014082P00LogY ^ 2) 0 6 = q11EdgeS001G014082P00LogH0 := by
  have hBridge1 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt2 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge6 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge8 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P00LogH0 = N3.frac (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524) (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P00LogH1 = N3.frac (180456126882008728687155697417966360710161687255758454104170437823490461367) (539585143589066171837185654002774664729694853597842646144462283006374636165) := rfl
  have hInt19 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539585143589066171837185654002774664729694853597842646144462283006374636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377954289010361 : Int) * (180456126882008728687155697417966360710161687255758454104170437823490461367 : Int) * (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) = (443799018435771400894487403137866252280068685278472570549176949289934194766511879244407829 : Int) * 1344757607643006649 * 539585143589066171837185654002774664729694853597842646144462283006374636165 := rfl
  have hBridge23 : ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH1) = N3.frac (443799018435771400894487403137866252280068685278472570549176949289934194766511879244407829) (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 + (443799018435771400894487403137866252280068685278472570549176949289934194766511879244407829 : Int) * 1) * (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) = (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524 : Int) * 1 * 241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH1)) = N3.frac (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524) (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524 : Int) * 241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 = (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524 : Int) * 241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P00LogY ^ 2) * q11EdgeS001G014082P00LogH1)) = q11EdgeS001G014082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 0 5 q11EdgeS001G014082P00LogH1 q11EdgeS001G014082P00LogH0 q11EdgeS001G014082P00LogH1_exact hBridge32
theorem q11EdgeS001G014082P00LogP0_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P00LogP0 := by
  have hBridge1 : q11EdgeS001G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P00LogP1_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P00LogP1 := by
  have hBridge1 : q11EdgeS001G014082P00LogP1 = N3.frac (7377954289010361) (1344757607643006649) := rfl
  have hBridge2 : q11EdgeS001G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt4 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge8 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge10 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7377954289010361 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1 * 1344757607643006649 := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogP0 * (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7377954289010361 : Int) * 1344757607643006649 = (7377954289010361 : Int) * 1344757607643006649 := rfl
  have hBridge19 : (q11EdgeS001G014082P00LogP0 * (q11EdgeS001G014082P00LogY ^ 2)) = q11EdgeS001G014082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 0 q11EdgeS001G014082P00LogP0 q11EdgeS001G014082P00LogP1 q11EdgeS001G014082P00LogP0_exact hBridge19
theorem q11EdgeS001G014082P00LogP2_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P00LogP2 := by
  have hBridge1 : q11EdgeS001G014082P00LogP2 = N3.frac (54434209490726381489776765350321) (1808373023313742614602115436658209201) := rfl
  have hBridge2 : q11EdgeS001G014082P00LogP1 = N3.frac (7377954289010361) (1344757607643006649) := rfl
  have hBridge3 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt4 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge8 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge10 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge9.trans hBridge8
  have hInt11 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1808373023313742614602115436658209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7377954289010361 : Int) * (7377954289010361 : Int) * (1808373023313742614602115436658209201 : Int) = (54434209490726381489776765350321 : Int) * 1344757607643006649 * 1344757607643006649 := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogP1 * (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (54434209490726381489776765350321) (1808373023313742614602115436658209201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1808373023313742614602115436658209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1808373023313742614602115436658209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54434209490726381489776765350321 : Int) * 1808373023313742614602115436658209201 = (54434209490726381489776765350321 : Int) * 1808373023313742614602115436658209201 := rfl
  have hBridge19 : (q11EdgeS001G014082P00LogP1 * (q11EdgeS001G014082P00LogY ^ 2)) = q11EdgeS001G014082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 1 q11EdgeS001G014082P00LogP1 q11EdgeS001G014082P00LogP2 q11EdgeS001G014082P00LogP1_exact hBridge19
theorem q11EdgeS001G014082P00LogP3_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P00LogP3 := by
  have hBridge1 : q11EdgeS001G014082P00LogP3 = N3.frac (401613109380993204882482111607562986542563675881) (2431823380557539606489232526002058197278908863675977449) := rfl
  have hBridge2 : q11EdgeS001G014082P00LogP2 = N3.frac (54434209490726381489776765350321) (1808373023313742614602115436658209201) := rfl
  have hBridge3 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt4 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge8 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge10 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge9.trans hBridge8
  have hInt11 : (1808373023313742614602115436658209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2431823380557539606489232526002058197278908863675977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54434209490726381489776765350321 : Int) * (7377954289010361 : Int) * (2431823380557539606489232526002058197278908863675977449 : Int) = (401613109380993204882482111607562986542563675881 : Int) * 1808373023313742614602115436658209201 * 1344757607643006649 := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogP2 * (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (401613109380993204882482111607562986542563675881) (2431823380557539606489232526002058197278908863675977449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2431823380557539606489232526002058197278908863675977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2431823380557539606489232526002058197278908863675977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401613109380993204882482111607562986542563675881 : Int) * 2431823380557539606489232526002058197278908863675977449 = (401613109380993204882482111607562986542563675881 : Int) * 2431823380557539606489232526002058197278908863675977449 := rfl
  have hBridge19 : (q11EdgeS001G014082P00LogP2 * (q11EdgeS001G014082P00LogY ^ 2)) = q11EdgeS001G014082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 2 q11EdgeS001G014082P00LogP2 q11EdgeS001G014082P00LogP3 q11EdgeS001G014082P00LogP2_exact hBridge19
theorem q11EdgeS001G014082P00LogP4_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P00LogP4 := by
  have hBridge1 : q11EdgeS001G014082P00LogP4 = N3.frac (2963083162880286064468861106896583418557722913625397305854803041) (3270212991448885889922337296986513119573908203623288764511892624281058401) := rfl
  have hBridge2 : q11EdgeS001G014082P00LogP3 = N3.frac (401613109380993204882482111607562986542563675881) (2431823380557539606489232526002058197278908863675977449) := rfl
  have hBridge3 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt4 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge8 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge10 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge9.trans hBridge8
  have hInt11 : (2431823380557539606489232526002058197278908863675977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3270212991448885889922337296986513119573908203623288764511892624281058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401613109380993204882482111607562986542563675881 : Int) * (7377954289010361 : Int) * (3270212991448885889922337296986513119573908203623288764511892624281058401 : Int) = (2963083162880286064468861106896583418557722913625397305854803041 : Int) * 2431823380557539606489232526002058197278908863675977449 * 1344757607643006649 := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogP3 * (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (2963083162880286064468861106896583418557722913625397305854803041) (3270212991448885889922337296986513119573908203623288764511892624281058401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3270212991448885889922337296986513119573908203623288764511892624281058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3270212991448885889922337296986513119573908203623288764511892624281058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2963083162880286064468861106896583418557722913625397305854803041 : Int) * 3270212991448885889922337296986513119573908203623288764511892624281058401 = (2963083162880286064468861106896583418557722913625397305854803041 : Int) * 3270212991448885889922337296986513119573908203623288764511892624281058401 := rfl
  have hBridge19 : (q11EdgeS001G014082P00LogP3 * (q11EdgeS001G014082P00LogY ^ 2)) = q11EdgeS001G014082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 3 q11EdgeS001G014082P00LogP3 q11EdgeS001G014082P00LogP4 q11EdgeS001G014082P00LogP3_exact hBridge19
theorem q11EdgeS001G014082P00LogP5_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P00LogP5 := by
  have hBridge1 : q11EdgeS001G014082P00LogP5 = N3.frac (21861492130266992667545566954486896982322789465455753159168561649082154463307801) (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249) := rfl
  have hBridge2 : q11EdgeS001G014082P00LogP4 = N3.frac (2963083162880286064468861106896583418557722913625397305854803041) (3270212991448885889922337296986513119573908203623288764511892624281058401) := rfl
  have hBridge3 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt4 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge8 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge10 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge9.trans hBridge8
  have hInt11 : (3270212991448885889922337296986513119573908203623288764511892624281058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2963083162880286064468861106896583418557722913625397305854803041 : Int) * (7377954289010361 : Int) * (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 : Int) = (21861492130266992667545566954486896982322789465455753159168561649082154463307801 : Int) * 3270212991448885889922337296986513119573908203623288764511892624281058401 * 1344757607643006649 := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogP4 * (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (21861492130266992667545566954486896982322789465455753159168561649082154463307801) (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21861492130266992667545566954486896982322789465455753159168561649082154463307801 : Int) * 4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 = (21861492130266992667545566954486896982322789465455753159168561649082154463307801 : Int) * 4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 := rfl
  have hBridge19 : (q11EdgeS001G014082P00LogP4 * (q11EdgeS001G014082P00LogY ^ 2)) = q11EdgeS001G014082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 4 q11EdgeS001G014082P00LogP4 q11EdgeS001G014082P00LogP5 q11EdgeS001G014082P00LogP4_exact hBridge19
theorem q11EdgeS001G014082P00LogP6_exact : (q11EdgeS001G014082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P00LogP6 := by
  have hBridge1 : q11EdgeS001G014082P00LogP6 = N3.frac (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161) (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601) := rfl
  have hBridge2 : q11EdgeS001G014082P00LogP5 = N3.frac (21861492130266992667545566954486896982322789465455753159168561649082154463307801) (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249) := rfl
  have hBridge3 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hInt4 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge8 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge10 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge9.trans hBridge8
  have hInt11 : (4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21861492130266992667545566954486896982322789465455753159168561649082154463307801 : Int) * (7377954289010361 : Int) * (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 : Int) = (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161 : Int) * 4397643798863883949295841490204776669535329254753877550280419815297288387742785803600308249 * 1344757607643006649 := rfl
  have hBridge15 : (q11EdgeS001G014082P00LogP5 * (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161) (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161 : Int) * 5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 = (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161 : Int) * 5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 := rfl
  have hBridge19 : (q11EdgeS001G014082P00LogP5 * (q11EdgeS001G014082P00LogY ^ 2)) = q11EdgeS001G014082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00LogY ^ 2) 5 q11EdgeS001G014082P00LogP5 q11EdgeS001G014082P00LogP6 q11EdgeS001G014082P00LogP5_exact hBridge19
def q11EdgeS001G014082P00LogPositive : QI := ⟨((1687428651715 : Rat) / 1099511627776), ((1687428651717 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P00LogPositive_exact : logPos q11EdgeS001G014082P00LogArgument q11EdgeS001G014082P00LogK = q11EdgeS001G014082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P00LogArgument q11EdgeS001G014082P00LogK q11EdgeS001G014082P00LogDown q11EdgeS001G014082P00LogUp q11EdgeS001G014082P00LogY q11EdgeS001G014082P00LogH0 q11EdgeS001G014082P00LogP6 q11EdgeS001G014082P00LogPositive
    q11EdgeS001G014082P00LogDown_exact q11EdgeS001G014082P00LogUp_exact q11EdgeS001G014082P00LogY_exact q11EdgeS001G014082P00LogH0_exact q11EdgeS001G014082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00LogDown = N3.frac (622765931) (536870912) := rfl
  have hBridge5 : q11EdgeS001G014082P00LogUp = N3.frac (1275424626689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P00LogY = N3.frac (85895019) (1159636843) := rfl
  have hBridge7 : q11EdgeS001G014082P00LogH0 = N3.frac (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524) (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695) := rfl
  have hBridge8 : q11EdgeS001G014082P00LogP6 = N3.frac (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161) (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (536870912 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536870911 rfl
  have hInt11 : (0 : Int) * 536870912 < (622765931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622765930 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1159636843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159636842 rfl
  have hInt15 : (0 : Int) * 1159636843 ≤ (85895019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85895019 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G014082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85895019 : Int) * (242314207955949388612165769364400583076723177696741737835972266790640795520619731077261361524 : Int) * (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) = (20813583496346223897880362390704806006986215806002007809513856739455160153418746692656255116069848956 : Int) * 1159636843 * 241870408937513617211271281961262716824443109011463265265423089841350861325853219198016953695 := rfl
  have hBridge21 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0) = N3.frac (20813583496346223897880362390704806006986215806002007809513856739455160153418746692656255116069848956) (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20813583496346223897880362390704806006986215806002007809513856739455160153418746692656255116069848956 : Int) * (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) = (41627166992692447795760724781409612013972431612004015619027713478910320306837493385312510232139697912 : Int) * 1 * 280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) = N3.frac (41627166992692447795760724781409612013972431612004015619027713478910320306837493385312510232139697912) (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6857819721763026156675529145494173509378958780796613760106118686009297960219403144086824783139887135682519958002863643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85895019 : Int) * (161293089626669612186611063125821709004245020458737137782064576151288739903168423717502821126161 : Int) * (6857819721763026156675529145494173509378958780796613760106118686009297960219403144086824783139887135682519958002863643 : Int) = (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * 1159636843 * 5913764954226300100983881162780694360345498940651210199697077653136705281637385113752223878885406485556547601 := rfl
  have hBridge31 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) = N3.frac (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059) (6857819721763026156675529145494173509378958780796613760106118686009297960219403144086824783139887135682519958002863643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1159636843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85895019 : Int) * (85895019 : Int) * (1344757607643006649 : Int) = (7377954289010361 : Int) * 1159636843 * 1159636843 := rfl
  have hBridge36 : (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) = N3.frac (7377954289010361) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G014082P00LogY ^ 2) = (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogY) := pow_two q11EdgeS001G014082P00LogY
  have hBridge38 : (q11EdgeS001G014082P00LogY ^ 2) = N3.frac (7377954289010361) (1344757607643006649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1344757607643006649 - (7377954289010361 : Int) * 1) * (1344757607643006649 : Int) = (1337379653353996288 : Int) * 1 * 1344757607643006649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2)) = N3.frac (1337379653353996288) (1344757607643006649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6857819721763026156675529145494173509378958780796613760106118686009297960219403144086824783139887135682519958002863643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1344757607643006649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6820194591299459907232602556932731584654739962401163648954019245718743936784025239448988075499446646408388230005129216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1337379653353996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * 1344757607643006649 * (6820194591299459907232602556932731584654739962401163648954019245718743936784025239448988075499446646408388230005129216 : Int) = (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * 6857819721763026156675529145494173509378958780796613760106118686009297960219403144086824783139887135682519958002863643 * (1337379653353996288 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))) = N3.frac (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059) (6820194591299459907232602556932731584654739962401163648954019245718743936784025239448988075499446646408388230005129216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6820194591299459907232602556932731584654739962401163648954019245718743936784025239448988075499446646408388230005129216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * (3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 : Int) = (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * 1 * 6820194591299459907232602556932731584654739962401163648954019245718743936784025239448988075499446646408388230005129216 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2)))) = N3.frac (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059) (3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G014082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G014082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G014082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G014082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275424626689 : Int) * 536870912 - (622765931 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 536870912 := rfl
  have hBridge70 : (q11EdgeS001G014082P00LogUp - q11EdgeS001G014082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275424626688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (622765931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 536870912 * (1275424626688 : Int) = (1 : Int) * 1099511627776 * (622765931 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G014082P00LogUp - q11EdgeS001G014082P00LogDown) / q11EdgeS001G014082P00LogDown) = N3.frac (1) (1275424626688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((41627166992692447795760724781409612013972431612004015619027713478910320306837493385312510232139697912 : Int) * 3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 - (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * 280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885) * (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) = (27835663081397208997077278480353081200075143754617598718741357986185051082364974248149901175176212669057502761117612083 : Int) * 280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 * 3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) = N3.frac (27835663081397208997077278480353081200075143754617598718741357986185051082364974248149901175176212669057502761117612083) (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G014082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((27835663081397208997077278480353081200075143754617598718741357986185051082364974248149901175176212669057502761117612083 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440) * (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 : Int) = (27450808423234435248209372376880767520842436321774242661779157480272269631902551240807600099538807383188313190230819447233883450437571 : Int) * 187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogK : Rat) * L2.lo)) = N3.frac (27450808423234435248209372376880767520842436321774242661779157480272269631902551240807600099538807383188313190230819447233883450437571) (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((41627166992692447795760724781409612013972431612004015619027713478910320306837493385312510232139697912 : Int) * 3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 + (13854272998051489245491588812802655085532097112958615165796054627741893188468709915414955453185200492059 : Int) * 280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885) * (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) = (27835663081398732967107064144170085274844552046677007249423783433853288648374025856400632733266908314157353133171738573 : Int) * 280481837435417275332389093430121545231900192167158111742866788962929483683243221392175372043346984885 * 3410097295649729953616301278466365792327369981200581824477009622859371968392012619724494037749723323204194115002564608 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) = N3.frac (27835663081398732967107064144170085274844552046677007249423783433853288648374025856400632733266908314157353133171738573) (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275424626688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27835663081398732967107064144170085274844552046677007249423783433853288648374025856400632733266908314157353133171738573 : Int) * 1275424626688 + (1 : Int) * 187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440) * (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) = (27835663081545786228692404196619552887860843611383549737374718425942732791425822229541952955324169155615215437183125453 : Int) * 187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 * 1275424626688 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogUp - q11EdgeS001G014082P00LogDown) / q11EdgeS001G014082P00LogDown)) = N3.frac (27835663081545786228692404196619552887860843611383549737374718425942732791425822229541952955324169155615215437183125453) (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G014082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27835663081545786228692404196619552887860843611383549737374718425942732791425822229541952955324169155615215437183125453 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440) * (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 : Int) = (27450808423248604677224554530466958887294032867699120901962927768519353840367490266677597381249534872156915086537618662126505573454909 : Int) * 187555351260735147448896570315650118578005348966032000346235529257265458261560694084847172076234782776230676325141053440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogUp - q11EdgeS001G014082P00LogDown) / q11EdgeS001G014082P00LogDown)) + ((q11EdgeS001G014082P00LogK : Rat) * L2.hi)) = N3.frac (27450808423248604677224554530466958887294032867699120901962927768519353840367490266677597381249534872156915086537618662126505573454909) (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687428651715 : Int) * 17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 ≤ (27450808423234435248209372376880767520842436321774242661779157480272269631902551240807600099538807383188313190230819447233883450437571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5912955676061559553698735233016212201588139191997948606051607153821237222992791859460605074038642428132711357523733172481109677572096 rfl
  have hInt114 : (27450808423234435248209372376880767520842436321774242661779157480272269631902551240807600099538807383188313190230819447233883450437571 : Int) * 1099511627776 < ((1687428651715 : Int)+1) * 17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11973716464130009531317188297147564060504961257185706212124236014176643546885661784800485402592024569417363823020266827518890322427903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogK : Rat) * L2.lo))) = N3.frac (1687428651715) 1099511627776 := root129_rdn_cert (1687428651715 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687428651717 : Int)-1) * 17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 < (27450808423248604677224554530466958887294032867699120901962927768519353840367490266677597381249534872156915086537618662126505573454909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3605735497009404775381316946285071263377052021873856795292043720852983012022823989656729954424529793791803639965504704143330727952383 rfl
  have hInt118 : (27450808423248604677224554530466958887294032867699120901962927768519353840367490266677597381249534872156915086537618662126505573454909 : Int) * 1099511627776 ≤ (1687428651717 : Int) * 17886672140191569085015923530163776262093100449183654818175843167997880769878453644261090476630666997550075180544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14280936643182164309634606583878704998716048427309798022883799447144897757855629654604360522206137203758271540578495295856669272047616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogUp - q11EdgeS001G014082P00LogDown) / q11EdgeS001G014082P00LogDown)) + ((q11EdgeS001G014082P00LogK : Rat) * L2.hi))) = N3.frac (1687428651717) 1099511627776 := root129_rup_cert (1687428651717 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G014082P00LogPositive.lo = N3.frac (1687428651715) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G014082P00LogPositive.hi = N3.frac (1687428651717) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687428651715 : Int) * 1099511627776 = (1687428651715 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogK : Rat) * L2.lo))) = q11EdgeS001G014082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687428651717 : Int) * 1099511627776 = (1687428651717 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P00LogY * q11EdgeS001G014082P00LogP6) / ((1 : Rat) - (q11EdgeS001G014082P00LogY ^ 2))))) + ((q11EdgeS001G014082P00LogUp - q11EdgeS001G014082P00LogDown) / q11EdgeS001G014082P00LogDown)) + ((q11EdgeS001G014082P00LogK : Rat) * L2.hi))) = q11EdgeS001G014082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G014082P00LogValue : QI := ⟨((1687428651715 : Rat) / 1099511627776), ((1687428651717 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P00LogValue_exact : logI q11EdgeS001G014082P00LogArgument = q11EdgeS001G014082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P00LogArgument q11EdgeS001G014082P00LogK q11EdgeS001G014082P00LogPositive q11EdgeS001G014082P00LogValue q11EdgeS001G014082P00LogK_exact q11EdgeS001G014082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00LogArgument = N3.frac (727533734495348392279524161391973537521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (727533734495348392279524161391973537521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727533734495348392279524161391973537520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P00LogPositive.lo = N3.frac (1687428651715) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082P00LogPositive.hi = N3.frac (1687428651717) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082P00LogValue.lo = N3.frac (1687428651715) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082P00LogValue.hi = N3.frac (1687428651717) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687428651715 : Int) * 1099511627776 = (1687428651715 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082P00LogPositive.lo = q11EdgeS001G014082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687428651717 : Int) * 1099511627776 = (1687428651717 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082P00LogPositive.hi = q11EdgeS001G014082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P00AtanMagnitude : Rat := ((2994027647919084079 : Rat) / 133027817500000000)
def q11EdgeS001G014082P00AtanReduced : Rat := ((133027817500000000 : Rat) / 2994027647919084079)
def q11EdgeS001G014082P00AtanRatio : Rat := ((133027817500000000 : Rat) / 2994027647919084079)
def q11EdgeS001G014082P00AtanDown : Rat := ((48852465427 : Rat) / 1099511627776)
def q11EdgeS001G014082P00AtanUp : Rat := ((12213116357 : Rat) / 274877906944)
def q11EdgeS001G014082P00AtanIndex : Nat := 0
theorem q11EdgeS001G014082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P00AtanArgument = q11EdgeS001G014082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P00AtanArgument = N3.frac (2994027647919084079) (133027817500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (133027817500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133027817499999999 rfl
  have hInt5 : (0 : Int) * 133027817500000000 ≤ (2994027647919084079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2994027647919084079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P00AtanMagnitude = N3.frac (2994027647919084079) (133027817500000000) := rfl
  have hInt8 : (133027817500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133027817500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2994027647919084079 : Int) * 133027817500000000 = (2994027647919084079 : Int) * 133027817500000000 := rfl
  have hBridge11 : q11EdgeS001G014082P00AtanArgument = q11EdgeS001G014082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P00AtanMagnitude = q11EdgeS001G014082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P00AtanMagnitude = N3.frac (2994027647919084079) (133027817500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (133027817500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133027817499999999 rfl
  have hInt5 : (1 : Int) * 133027817500000000 < (2994027647919084079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2860999830419084078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (133027817500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 133027817500000000 * (2994027647919084079 : Int) = (133027817500000000 : Int) * 1 * (2994027647919084079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P00AtanMagnitude) = N3.frac (133027817500000000) (2994027647919084079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P00AtanReduced = N3.frac (133027817500000000) (2994027647919084079) := rfl
  have hInt14 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (133027817500000000 : Int) * 2994027647919084079 = (133027817500000000 : Int) * 2994027647919084079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P00AtanMagnitude) = q11EdgeS001G014082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P00AtanIndex_exact : atIdx q11EdgeS001G014082P00AtanReduced = q11EdgeS001G014082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P00AtanReduced = N3.frac (133027817500000000) (2994027647919084079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2994027647919084079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2994027647919084078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (133027817500000000 : Int) * 8 < (1 : Int) * 2994027647919084079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1929805107919084078 rfl
  have hBridge13 : q11EdgeS001G014082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P00AtanIndex]
theorem q11EdgeS001G014082P00AtanRatio_exact : (q11EdgeS001G014082P00AtanReduced - (q11EdgeS001G014082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P00AtanReduced * ((q11EdgeS001G014082P00AtanIndex : Rat) / 4)) = q11EdgeS001G014082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P00AtanReduced = N3.frac (133027817500000000) (2994027647919084079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((133027817500000000 : Int) * 1 - (0 : Int) * 2994027647919084079) * (2994027647919084079 : Int) = (133027817500000000 : Int) * 2994027647919084079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P00AtanReduced - ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (133027817500000000) (2994027647919084079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133027817500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2994027647919084079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P00AtanReduced * ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P00AtanReduced * ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (133027817500000000 : Int) * 1 * (2994027647919084079 : Int) = (133027817500000000 : Int) * 2994027647919084079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P00AtanReduced - ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P00AtanReduced * ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (133027817500000000) (2994027647919084079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P00AtanRatio = N3.frac (133027817500000000) (2994027647919084079) := rfl
  have hInt35 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2994027647919084079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (133027817500000000 : Int) * 2994027647919084079 = (133027817500000000 : Int) * 2994027647919084079 := rfl
  have hBridge38 : ((q11EdgeS001G014082P00AtanReduced - ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P00AtanReduced * ((q11EdgeS001G014082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P00AtanDown_exact : rdn q11EdgeS001G014082P00AtanRatio = q11EdgeS001G014082P00AtanDown := by
  have hBridge1 : q11EdgeS001G014082P00AtanRatio = N3.frac (133027817500000000) (2994027647919084079) := rfl
  have hInt2 : 0 < (2994027647919084079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48852465427 : Int) * 2994027647919084079 ≤ (133027817500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1464475417146363267 rfl
  have hInt4 : (133027817500000000 : Int) * 1099511627776 < ((48852465427 : Int)+1) * 2994027647919084079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529552230772720811 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P00AtanRatio) = N3.frac (48852465427) 1099511627776 := root129_rdn_cert (48852465427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48852465427 : Int) * 1099511627776 = (48852465427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P00AtanRatio) = q11EdgeS001G014082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P00AtanUp_exact : rup q11EdgeS001G014082P00AtanRatio = q11EdgeS001G014082P00AtanUp := by
  have hBridge1 : q11EdgeS001G014082P00AtanRatio = N3.frac (133027817500000000) (2994027647919084079) := rfl
  have hInt2 : 0 < (2994027647919084079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48852465428 : Int)-1) * 2994027647919084079 < (133027817500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464475417146363266 rfl
  have hInt4 : (133027817500000000 : Int) * 1099511627776 ≤ (48852465428 : Int) * 2994027647919084079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1529552230772720812 rfl
  have hBridge5 : (rup q11EdgeS001G014082P00AtanRatio) = N3.frac (48852465428) 1099511627776 := root129_rup_cert (48852465428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P00AtanUp = N3.frac (12213116357) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48852465428 : Int) * 274877906944 = (12213116357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P00AtanRatio) = q11EdgeS001G014082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P00AtanH0 : Rat := ((8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G014082P00AtanH1 : Rat := ((2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G014082P00AtanH2 : Rat := ((1222701119277768324949910472005039753872618684596828503596729118407884992413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G014082P00AtanH3 : Rat := ((144466862211110167063951600559412048806654032401199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G014082P00AtanH4 : Rat := ((13276704945356254849136975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G014082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P00AtanP1 : Rat := ((2386563378296230292329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G014082P00AtanP2 : Rat := ((5695684758624715618341003840817324796244241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G014082P00AtanP3 : Rat := ((13593112659253750301458494193877616508420445420685269872712727289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G014082P00AtanP4 : Rat := ((32440824869629885015329071248924572983036979207794413579272903340326570067059325666081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G014082P00AtanP5 : Rat := ((77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G014082P00AtanP6 : Rat := ((184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G014082P00AtanH6_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 6 0 = q11EdgeS001G014082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P00AtanH5_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 5 1 = q11EdgeS001G014082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2386563378296230292329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH6)) = q11EdgeS001G014082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P00AtanDown ^ 2) 5 0 q11EdgeS001G014082P00AtanH6 q11EdgeS001G014082P00AtanH5 q11EdgeS001G014082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6f9efd607bb9951 : q11EdgeS001G014082P00AtanH4 = N3.frac (13276704945356254849136975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanH4_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 4 2 = q11EdgeS001G014082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH4 = N3.frac (13276704945356254849136975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6f9efd607bb9951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2386563378296230292329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2386563378296230292329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH5) = N3.frac (-2386563378296230292329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2386563378296230292329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276704945356254849136975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH5)) = N3.frac (13276704945356254849136975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276704945356254849136975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276704945356254849136975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH5)) = q11EdgeS001G014082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P00AtanDown ^ 2) 4 1 q11EdgeS001G014082P00AtanH5 q11EdgeS001G014082P00AtanH4 q11EdgeS001G014082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6df25eb5271701ff : q11EdgeS001G014082P00AtanH3 = N3.frac (144466862211110167063951600559412048806654032401199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanH3_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 3 3 = q11EdgeS001G014082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH3 = N3.frac (144466862211110167063951600559412048806654032401199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6df25eb5271701ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P00AtanH4 = N3.frac (13276704945356254849136975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6f9efd607bb9951
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2386563378296230292329 : Int) * (13276704945356254849136975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-31685697807031691173313982785710019897612764775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH4) = N3.frac (-31685697807031691173313982785710019897612764775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-31685697807031691173313982785710019897612764775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144466862211110167063951600559412048806654032401199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH4)) = N3.frac (144466862211110167063951600559412048806654032401199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144466862211110167063951600559412048806654032401199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144466862211110167063951600559412048806654032401199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH4)) = q11EdgeS001G014082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P00AtanDown ^ 2) 3 2 q11EdgeS001G014082P00AtanH4 q11EdgeS001G014082P00AtanH3 q11EdgeS001G014082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3088dfd1e3ba7c10 : q11EdgeS001G014082P00AtanH2 = N3.frac (1222701119277768324949910472005039753872618684596828503596729118407884992413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanH2_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 2 4 = q11EdgeS001G014082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH2 = N3.frac (1222701119277768324949910472005039753872618684596828503596729118407884992413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3088dfd1e3ba7c10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P00AtanH3 = N3.frac (144466862211110167063951600559412048806654032401199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6df25eb5271701ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2386563378296230292329 : Int) * (144466862211110167063951600559412048806654032401199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-344779322730403090262939201960555519165531187595086876308795817580102471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH3) = N3.frac (-344779322730403090262939201960555519165531187595086876308795817580102471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-344779322730403090262939201960555519165531187595086876308795817580102471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222701119277768324949910472005039753872618684596828503596729118407884992413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH3)) = N3.frac (1222701119277768324949910472005039753872618684596828503596729118407884992413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222701119277768324949910472005039753872618684596828503596729118407884992413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222701119277768324949910472005039753872618684596828503596729118407884992413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH3)) = q11EdgeS001G014082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P00AtanDown ^ 2) 2 3 q11EdgeS001G014082P00AtanH3 q11EdgeS001G014082P00AtanH2 q11EdgeS001G014082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e14c68a4a811a1c : q11EdgeS001G014082P00AtanH1 = N3.frac (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanH1_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 1 5 = q11EdgeS001G014082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH1 = N3.frac (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e14c68a4a811a1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P00AtanH2 = N3.frac (1222701119277768324949910472005039753872618684596828503596729118407884992413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3088dfd1e3ba7c10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2386563378296230292329 : Int) * (1222701119277768324949910472005039753872618684596828503596729118407884992413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2918053713870132803888508825116570751430956726668275644397360951705222684002867877475114937099877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH2) = N3.frac (-2918053713870132803888508825116570751430956726668275644397360951705222684002867877475114937099877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2918053713870132803888508825116570751430956726668275644397360951705222684002867877475114937099877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH2)) = N3.frac (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH2)) = q11EdgeS001G014082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P00AtanDown ^ 2) 1 4 q11EdgeS001G014082P00AtanH2 q11EdgeS001G014082P00AtanH1 q11EdgeS001G014082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8de22a49980d009 : q11EdgeS001G014082P00AtanH0 = N3.frac (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanH0_exact : hsum (-q11EdgeS001G014082P00AtanDown ^ 2) 0 6 = q11EdgeS001G014082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge8 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (-2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P00AtanH0 = N3.frac (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8de22a49980d009
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P00AtanH1 = N3.frac (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e14c68a4a811a1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2386563378296230292329 : Int) * (2464146972774781012362361561800716121614692766595265673644435696082958560592636967399046095474645403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5880842923963810384160471152559533758348839119825226358650347342278637247656878777483093231931271713994051585738306013587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH1) = N3.frac (-5880842923963810384160471152559533758348839119825226358650347342278637247656878777483093231931271713994051585738306013587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5880842923963810384160471152559533758348839119825226358650347342278637247656878777483093231931271713994051585738306013587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH1)) = N3.frac (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P00AtanDown ^ 2)) * q11EdgeS001G014082P00AtanH1)) = q11EdgeS001G014082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P00AtanDown ^ 2) 0 5 q11EdgeS001G014082P00AtanH1 q11EdgeS001G014082P00AtanH0 q11EdgeS001G014082P00AtanH1_exact hBridge33
theorem q11EdgeS001G014082P00AtanP0_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98cf1a4ea81ef175 : q11EdgeS001G014082P00AtanP1 = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanP1_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP1 = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98cf1a4ea81ef175
  have hBridge2 : q11EdgeS001G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge10 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2386563378296230292329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00AtanP0 * (q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2386563378296230292329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2386563378296230292329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P00AtanP0 * (q11EdgeS001G014082P00AtanDown ^ 2)) = q11EdgeS001G014082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00AtanDown ^ 2) 0 q11EdgeS001G014082P00AtanP0 q11EdgeS001G014082P00AtanP1 q11EdgeS001G014082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77d5c1cdded9cc76 : q11EdgeS001G014082P00AtanP2 = N3.frac (5695684758624715618341003840817324796244241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanP2_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP2 = N3.frac (5695684758624715618341003840817324796244241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77d5c1cdded9cc76
  have hBridge2 : q11EdgeS001G014082P00AtanP1 = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98cf1a4ea81ef175
  have hBridge3 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge10 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2386563378296230292329 : Int) * (2386563378296230292329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5695684758624715618341003840817324796244241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00AtanP1 * (q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (5695684758624715618341003840817324796244241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5695684758624715618341003840817324796244241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5695684758624715618341003840817324796244241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P00AtanP1 * (q11EdgeS001G014082P00AtanDown ^ 2)) = q11EdgeS001G014082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00AtanDown ^ 2) 1 q11EdgeS001G014082P00AtanP1 q11EdgeS001G014082P00AtanP2 q11EdgeS001G014082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ee94f2f40a1e2a3 : q11EdgeS001G014082P00AtanP3 = N3.frac (13593112659253750301458494193877616508420445420685269872712727289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanP3_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP3 = N3.frac (13593112659253750301458494193877616508420445420685269872712727289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ee94f2f40a1e2a3
  have hBridge2 : q11EdgeS001G014082P00AtanP2 = N3.frac (5695684758624715618341003840817324796244241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77d5c1cdded9cc76
  have hBridge3 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge10 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5695684758624715618341003840817324796244241 : Int) * (2386563378296230292329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13593112659253750301458494193877616508420445420685269872712727289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00AtanP2 * (q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (13593112659253750301458494193877616508420445420685269872712727289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13593112659253750301458494193877616508420445420685269872712727289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13593112659253750301458494193877616508420445420685269872712727289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P00AtanP2 * (q11EdgeS001G014082P00AtanDown ^ 2)) = q11EdgeS001G014082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00AtanDown ^ 2) 2 q11EdgeS001G014082P00AtanP2 q11EdgeS001G014082P00AtanP3 q11EdgeS001G014082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5bd47f18baefe9c7 : q11EdgeS001G014082P00AtanP4 = N3.frac (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanP4_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP4 = N3.frac (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bd47f18baefe9c7
  have hBridge2 : q11EdgeS001G014082P00AtanP3 = N3.frac (13593112659253750301458494193877616508420445420685269872712727289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ee94f2f40a1e2a3
  have hBridge3 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge10 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13593112659253750301458494193877616508420445420685269872712727289 : Int) * (2386563378296230292329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00AtanP3 * (q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P00AtanP3 * (q11EdgeS001G014082P00AtanDown ^ 2)) = q11EdgeS001G014082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00AtanDown ^ 2) 3 q11EdgeS001G014082P00AtanP3 q11EdgeS001G014082P00AtanP4 q11EdgeS001G014082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c854563f03244196 : q11EdgeS001G014082P00AtanP5 = N3.frac (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanP5_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP5 = N3.frac (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c854563f03244196
  have hBridge2 : q11EdgeS001G014082P00AtanP4 = N3.frac (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bd47f18baefe9c7
  have hBridge3 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge10 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32440824869629885015329071248924572983036979207794413579272903340326570067059325666081 : Int) * (2386563378296230292329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00AtanP4 * (q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P00AtanP4 * (q11EdgeS001G014082P00AtanDown ^ 2)) = q11EdgeS001G014082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00AtanDown ^ 2) 4 q11EdgeS001G014082P00AtanP4 q11EdgeS001G014082P00AtanP5 q11EdgeS001G014082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa173b7387117b58 : q11EdgeS001G014082P00AtanP6 = N3.frac (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanP6_exact : (q11EdgeS001G014082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P00AtanP6 = N3.frac (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa173b7387117b58
  have hBridge2 : q11EdgeS001G014082P00AtanP5 = N3.frac (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c854563f03244196
  have hBridge3 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48852465427 : Int) * (48852465427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2386563378296230292329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P00AtanDown ^ 2) = (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanDown) := pow_two q11EdgeS001G014082P00AtanDown
  have hBridge10 : (q11EdgeS001G014082P00AtanDown ^ 2) = N3.frac (2386563378296230292329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77422084595580263026459684213561695187805265178706139510220644949678402054168291213335256557066787269792649 : Int) * (2386563378296230292329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P00AtanP5 * (q11EdgeS001G014082P00AtanDown ^ 2)) = N3.frac (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P00AtanP5 * (q11EdgeS001G014082P00AtanDown ^ 2)) = q11EdgeS001G014082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P00AtanDown ^ 2) 5 q11EdgeS001G014082P00AtanP5 q11EdgeS001G014082P00AtanP6 q11EdgeS001G014082P00AtanP5_exact hBridge19
def q11EdgeS001G014082P00AtanSeries : QI := ⟨((6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Rat) / (45045 * 2 ^ 520)), ((6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082P00AtanShifted : QI := ⟨((6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Rat) / (45045 * 2 ^ 520)), ((6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082P00AtanPositive : QI := ⟨((4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G014082P00AtanValue : QI := ⟨((839144234793 : Rat) / 549755813888), ((419572117397 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6bd8d9070303bce0 : q11EdgeS001G014082P00AtanSeries.lo = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcd81ccd4a2d8730 : q11EdgeS001G014082P00AtanSeries.hi = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanSeries_exact : atser q11EdgeS001G014082P00AtanRatio = q11EdgeS001G014082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P00AtanRatio q11EdgeS001G014082P00AtanDown q11EdgeS001G014082P00AtanUp q11EdgeS001G014082P00AtanH0 q11EdgeS001G014082P00AtanP6 q11EdgeS001G014082P00AtanSeries
    q11EdgeS001G014082P00AtanDown_exact q11EdgeS001G014082P00AtanUp_exact q11EdgeS001G014082P00AtanH0_exact q11EdgeS001G014082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00AtanDown = N3.frac (48852465427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P00AtanUp = N3.frac (12213116357) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G014082P00AtanH0 = N3.frac (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8de22a49980d009
  have hBridge7 : q11EdgeS001G014082P00AtanP6 = N3.frac (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa173b7387117b58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48852465427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48852465427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48852465427 : Int) * (8941614984647174452773599459837876610794081733033434245599584323071065373040697860614238055883746314211410439299831758534253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (436819936899021225747359911870075742153909812879228090318231520028400419600527550099609929609008410746251607254801913070711206877771031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanH0) = N3.frac (436819936899021225747359911870075742153909812879228090318231520028400419600527550099609929609008410746251607254801913070711206877771031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48852465427 : Int) * (184772711767164563151025436395241935195331285502839044238664932069542845756772166593628975534418666751185850220715854204485289521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) = N3.frac (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) / (13 : Rat)) = N3.frac (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((436819936899021225747359911870075742153909812879228090318231520028400419600527550099609929609008410746251607254801913070711206877771031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanH0) - ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) / (13 : Rat))) = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((436819936899021225747359911870075742153909812879228090318231520028400419600527550099609929609008410746251607254801913070711206877771031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9026602513458442895155028311096144146430496116838910719015102130564645432027905919631143885760616766005741159159121586715390194654737890467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6865077703115577859581161111161610817541206341530531134539272393698180646876017048040262062826288122832848308806749913547357346217291762794620186124744775105083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanH0) + ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) / (13 : Rat))) = N3.frac (6865077703115577859581161111161610817541206341530531134539272393698180646876017048040262062826288122832848308806749913547357346217291762794620186124744775105083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12213116357 : Int) * 1099511627776 - (48852465427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G014082P00AtanUp - q11EdgeS001G014082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6865077703115577859581161111161610817541206341530531134539272393698180646876017048040262062826288122832848308806749913547357346217291762794620186124744775105083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanH0) + ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P00AtanUp - q11EdgeS001G014082P00AtanDown)) = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P00AtanSeries.lo = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bd8d9070303bce0
  have hBridge52 : q11EdgeS001G014082P00AtanSeries.hi = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcd81ccd4a2d8730
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanH0) - ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) / (13 : Rat))) = q11EdgeS001G014082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanH0) + ((q11EdgeS001G014082P00AtanDown * q11EdgeS001G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P00AtanUp - q11EdgeS001G014082P00AtanDown)) = q11EdgeS001G014082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11e40549c40fa095 : q11EdgeS001G014082P00AtanShifted.lo = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f907ce82c5b43c10 : q11EdgeS001G014082P00AtanShifted.hi = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanShifted_exact : atanS q11EdgeS001G014082P00AtanReduced = q11EdgeS001G014082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P00AtanReduced q11EdgeS001G014082P00AtanRatio q11EdgeS001G014082P00AtanIndex q11EdgeS001G014082P00AtanSeries q11EdgeS001G014082P00AtanShifted
    q11EdgeS001G014082P00AtanIndex_exact q11EdgeS001G014082P00AtanRatio_exact q11EdgeS001G014082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00AtanSeries.lo = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bd8d9070303bce0
  have hBridge5 : q11EdgeS001G014082P00AtanSeries.hi = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcd81ccd4a2d8730
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P00AtanSeries.lo) = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P00AtanSeries.hi) = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P00AtanShifted.lo = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e40549c40fa095
  have hBridge17 : q11EdgeS001G014082P00AtanShifted.hi = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f907ce82c5b43c10
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P00AtanSeries.lo) = q11EdgeS001G014082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P00AtanSeries.hi) = q11EdgeS001G014082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ad5f28638dfb2e8 : q11EdgeS001G014082P00AtanPositive.lo = N3.frac (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7484f1cf72f8c38 : q11EdgeS001G014082P00AtanPositive.hi = N3.frac (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P00AtanPositive_exact : atanP q11EdgeS001G014082P00AtanMagnitude = q11EdgeS001G014082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P00AtanMagnitude q11EdgeS001G014082P00AtanReduced q11EdgeS001G014082P00AtanShifted q11EdgeS001G014082P00AtanPositive
    q11EdgeS001G014082P00AtanReduced_exact q11EdgeS001G014082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00AtanMagnitude = N3.frac (2994027647919084079) (133027817500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133027817500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133027817499999999 rfl
  have hInt7 : (1 : Int) * 133027817500000000 < (2994027647919084079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2860999830419084078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P00AtanShifted.lo = N3.frac (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e40549c40fa095
  have hBridge24 : q11EdgeS001G014082P00AtanShifted.hi = N3.frac (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f907ce82c5b43c10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6865077703256197023030144981224194864757239517772976737875616019188631372122341918015398405184607311245343304647644317659721107545617216859093726936366616083003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P00AtanShifted.hi) = N3.frac (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6865077703115577797026805692894601554116860145634252199775934304004529364101359283227269218872900099789021180485675725127571113244579166856966137167411194168773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P00AtanShifted.lo) = N3.frac (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P00AtanPositive.lo = N3.frac (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ad5f28638dfb2e8
  have hBridge46 : q11EdgeS001G014082P00AtanPositive.hi = N3.frac (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7484f1cf72f8c38
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P00AtanShifted.hi) = q11EdgeS001G014082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P00AtanShifted.lo) = q11EdgeS001G014082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P00AtanValue_exact : atanI q11EdgeS001G014082P00AtanArgument = q11EdgeS001G014082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P00AtanArgument q11EdgeS001G014082P00AtanMagnitude q11EdgeS001G014082P00AtanPositive q11EdgeS001G014082P00AtanValue
    q11EdgeS001G014082P00AtanMagnitude_exact q11EdgeS001G014082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00AtanArgument = N3.frac (2994027647919084079) (133027817500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133027817500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133027817499999999 rfl
  have hInt7 : (0 : Int) * 133027817500000000 ≤ (2994027647919084079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2994027647919084079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P00AtanPositive.lo = N3.frac (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ad5f28638dfb2e8
  have hBridge10 : q11EdgeS001G014082P00AtanPositive.hi = N3.frac (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7484f1cf72f8c38
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678288469586 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2244258641101149079494247186190495919066110196690244013521722975178905765461323748268353179489160850984444151807600844017888517938309312720853335075516463040112748749737951232 rfl
  have hInt13 : (4501333629977526536281646929513963425807478521447026471820102241335716832705334382683597898425463933629600393110801768218675308051174606320894216940424248134975155485735843057 : Int) * 1099511627776 < ((1678288469586 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 704738957552485131200635411681488157165862622589953055323774218338901171719647558225984846687246204192789661922918023954315308483878837880890335429752375359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P00AtanPositive.lo) = N3.frac (1678288469586) 1099511627776 := root129_rdn_cert (1678288469586 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678288469588 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2244259969173350570805059779375497219526046029281124563806711503955179354856317340801482861994937365556399008562371218088746075562733261068132932712271439545878453218101428223 rfl
  have hInt17 : (4501333629980208635181038128908781762240293666479437626219581840295095837916905440023946355152531418554412211647483070167309089010639846572966226783155218755427530759648905999 : Int) * 1099511627776 ≤ (1678288469588 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 704737629480283639889822818496486856705926789999072505038785689562627582324653965692855164181469689620834805168147649883457750859454889533610737792997398854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G014082P00AtanPositive.hi) = N3.frac (1678288469588) 1099511627776 := root129_rup_cert (1678288469588 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P00AtanValue.lo = N3.frac (839144234793) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082P00AtanValue.hi = N3.frac (419572117397) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678288469586 : Int) * 549755813888 = (839144234793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P00AtanPositive.lo) = q11EdgeS001G014082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678288469588 : Int) * 274877906944 = (419572117397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P00AtanPositive.hi) = q11EdgeS001G014082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P00 : EV := ⟨⟨((-97498365903 : Rat) / 274877906944), ((-389993463609 : Rat) / 1099511627776)⟩, ⟨((1687428651715 : Rat) / 2199023255552), ((1687428651717 : Rat) / 2199023255552)⟩, ⟨((839144234793 : Rat) / 549755813888), ((419572117397 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G014082P00AtU_exact : edge q11EdgeS001G014082P00U q11EdgeS001G014082Y = q11EdgeS001G014082P00 := by
  refine q11Edge082_exact q11EdgeS001G014082P00U q11EdgeS001G014082Y q11EdgeS001G014082P00LogArgument q11EdgeS001G014082P00AtanArgument q11EdgeS001G014082P00LogValue q11EdgeS001G014082P00AtanValue q11EdgeS001G014082P00
    q11EdgeS001G014082P00LogArgument_exact q11EdgeS001G014082P00AtanArgument_exact q11EdgeS001G014082P00LogValue_exact q11EdgeS001G014082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P00U = N3.frac (26946248831271756711) (12521866988326445000) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (26946248831271756711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26946248831271756711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P00LogValue.lo = N3.frac (1687428651715) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082P00LogValue.hi = N3.frac (1687428651717) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687428651715 : Int) * (2199023255552 : Int) = (1687428651715 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) = N3.frac (1687428651715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687428651717 : Int) * (2199023255552 : Int) = (1687428651717 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) = N3.frac (1687428651717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P00AtanValue.lo = N3.frac (839144234793) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082P00AtanValue.hi = N3.frac (419572117397) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687428651715 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511594603837 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511594603837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26946248831271756711 : Int) * (-511594603837 : Int) * (27535876710258736664034672640000 : Int) = (-13785555495727698631451091100107 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) - (1 : Rat))) = N3.frac (-13785555495727698631451091100107) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (839144234793 : Int) * (43024807359779276037554176 : Int) = (6279160844374894928109375 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.lo) = N3.frac (6279160844374894928109375) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13785555495727698631451091100107 : Int) * 43024807359779276037554176 + (6279160844374894928109375 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (-9766892555327765877461091100107 : Int) * 27535876710258736664034672640000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.lo)) = N3.frac (-9766892555327765877461091100107) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687428651717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511594603835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511594603835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5507175342051747332806934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26946248831271756711 : Int) * (-511594603835 : Int) * (5507175342051747332806934528000 : Int) = (-2757111099134761226757709517337 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2757111099134761226757709517337) (5507175342051747332806934528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21512403679889638018777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (419572117397 : Int) * (21512403679889638018777088 : Int) = (3139580422191188871421875 : Int) * 2504373397665289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.hi) = N3.frac (3139580422191188871421875) (21512403679889638018777088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5507175342051747332806934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21512403679889638018777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5507175342051747332806934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2757111099134761226757709517337 : Int) * 21512403679889638018777088 + (3139580422191188871421875 : Int) * 5507175342051747332806934528000) * (5507175342051747332806934528000 : Int) = (-1953378511053816875673709517337 : Int) * 5507175342051747332806934528000 * 21512403679889638018777088 := rfl
  have hBridge77 : ((q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.hi)) = N3.frac (-1953378511053816875673709517337) (5507175342051747332806934528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-389993463612 : Int) * 27535876710258736664034672640000 ≤ (-9766892555327765877461091100107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5080883153623147750497837907968 rfl
  have hInt80 : (-9766892555327765877461091100107 : Int) * 1099511627776 < ((-389993463612 : Int)+1) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22454993556635588913536834732031 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.lo))) = N3.frac (-389993463612) 1099511627776 := root129_rdn_cert (-389993463612 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5507175342051747332806934528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-389993463609 : Int)-1) * 5507175342051747332806934528000 < (-1953378511053816875673709517337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2906024064136811945832363327487 rfl
  have hInt84 : (-1953378511053816875673709517337 : Int) * 1099511627776 ≤ (-389993463609 : Int) * 5507175342051747332806934528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2601151277914935386974571200512 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.hi))) = N3.frac (-389993463609) 1099511627776 := root129_rup_cert (-389993463609 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P00.g.lo = N3.frac (-97498365903) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-389993463612 : Int) * 274877906944 = (-97498365903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.lo))) = q11EdgeS001G014082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P00.g.hi = N3.frac (-389993463609) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-389993463609 : Int) * 1099511627776 = (-389993463609 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P00AtanValue.hi))) = q11EdgeS001G014082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P00.l.lo = N3.frac (1687428651715) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687428651715 : Int) * 2199023255552 = (1687428651715 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.lo) = q11EdgeS001G014082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P00.l.hi = N3.frac (1687428651717) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687428651717 : Int) * 2199023255552 = (1687428651717 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P00LogValue.hi) = q11EdgeS001G014082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P00.a.lo = N3.frac (839144234793) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839144234793 : Int) * 549755813888 = (839144234793 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082P00AtanValue.lo = q11EdgeS001G014082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P00.a.hi = N3.frac (419572117397) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419572117397 : Int) * 274877906944 = (419572117397 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G014082P00AtanValue.hi = q11EdgeS001G014082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P00_exact : edge (q11EdgeS001G014082X - pinnedEdge 0) q11EdgeS001G014082Y = q11EdgeS001G014082P00 := by
  rw [q11EdgeS001G014082P00U_exact]
  exact q11EdgeS001G014082P00AtU_exact

end Li2Lean.P0.Q11Data
end
