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
def q11EdgeS001G014082F03U : Rat := ((73903250037495925461 : Rat) / 12521866988326445000)
def q11EdgeS001G014082F03LogArgument : Rat := ((5463123774523175385863490926176868062521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082F03AtanArgument : Rat := ((24634416679165308487 : Rat) / 399083452500000000)
theorem q11EdgeS001G014082F03U_exact : q11EdgeS001G014082X + frequencyEdge 3 = q11EdgeS001G014082F03U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 2 + (7 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (73903250037495925461 : Int) * 12521866988326445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G014082X + frequencyEdge 3) = N3.frac (73903250037495925461) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082F03U = N3.frac (73903250037495925461) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73903250037495925461 : Int) * 12521866988326445000 = (73903250037495925461 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X + frequencyEdge 3) = q11EdgeS001G014082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082F03LogArgument_exact : q11EdgeS001G014082F03U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082F03LogArgument := by
  have hBridge1 : q11EdgeS001G014082F03U = N3.frac (73903250037495925461) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73903250037495925461 : Int) * (73903250037495925461 : Int) * (156797152873339593881901886338025000000 : Int) = (5461690366104641508057240926176868062521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082F03U * q11EdgeS001G014082F03U) = N3.frac (5461690366104641508057240926176868062521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03U ^ 2) = (q11EdgeS001G014082F03U * q11EdgeS001G014082F03U) := pow_two q11EdgeS001G014082F03U
  have hBridge8 : (q11EdgeS001G014082F03U ^ 2) = N3.frac (5461690366104641508057240926176868062521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5461690366104641508057240926176868062521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (5463123774523175385863490926176868062521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082F03U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (5463123774523175385863490926176868062521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082F03LogArgument = N3.frac (5463123774523175385863490926176868062521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5463123774523175385863490926176868062521 : Int) * 156797152873339593881901886338025000000 = (5463123774523175385863490926176868062521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082F03U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082F03AtanArgument_exact : q11EdgeS001G014082F03U / q11EdgeS001G014082Y = q11EdgeS001G014082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G014082F03U = N3.frac (73903250037495925461) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73903250037495925461 : Int) * 2504373397665289 * (399083452500000000 : Int) = (24634416679165308487 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082F03U / q11EdgeS001G014082Y) = N3.frac (24634416679165308487) (399083452500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082F03AtanArgument = N3.frac (24634416679165308487) (399083452500000000) := rfl
  have hInt10 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24634416679165308487 : Int) * 399083452500000000 = (24634416679165308487 : Int) * 399083452500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082F03U / q11EdgeS001G014082Y) = q11EdgeS001G014082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082F03LogK : Int := 5
def q11EdgeS001G014082F03LogDown : Rat := ((1197161428793 : Rat) / 1099511627776)
def q11EdgeS001G014082F03LogUp : Rat := ((598580714397 : Rat) / 549755813888)
def q11EdgeS001G014082F03LogY : Rat := ((97649801017 : Rat) / 2296673056569)
theorem q11EdgeS001G014082F03LogK_exact : logRed q11EdgeS001G014082F03LogArgument = q11EdgeS001G014082F03LogK := by
  have hBridge1 : q11EdgeS001G014082F03LogArgument = N3.frac (5463123774523175385863490926176868062521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23189349905649389582958847922683360119 : Int) * 5463123774523175385863490926176868062521 + (807962941059439060523143391727471473026 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082F03LogArgument.num = (5463123774523175385863490926176868062521 : Int) ∧ q11EdgeS001G014082F03LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (-23189349905649389582958847922683360119) (807962941059439060523143391727471473026) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5463123774523175385863490926176868062521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5463123774523175385863490926176868062521 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5463123774523175385863490926176868062521 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10035017783893734008441720725633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5463123774523175385863490926176868062521 : Int) * 1 * (10035017783893734008441720725633600000000 : Int) = (5463123774523175385863490926176868062521 : Int) * 156797152873339593881901886338025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082F03LogArgument / pow2z (6 : Int)) = N3.frac (5463123774523175385863490926176868062521) (10035017783893734008441720725633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10035017783893734008441720725633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10035017783893734008441720725633599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5463123774523175385863490926176868062521 : Int) * 3 ≤ (4 : Int) * 10035017783893734008441720725633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23750699812005409876176410124003795812437 rfl
  have hBridge42 : (q11EdgeS001G014082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10035017783893734008441720725633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10035017783893734008441720725633599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5463123774523175385863490926176868062521 : Int) * 3 < (2 : Int) * 10035017783893734008441720725633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3680664244217941859292968672736595812436 rfl
  have hBridge46 : (q11EdgeS001G014082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 126 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G014082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5463123774523175385863490926176868062521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G014082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS001G014082F03LogDown_exact : rdn (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK) = q11EdgeS001G014082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogArgument = N3.frac (5463123774523175385863490926176868062521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5017508891946867004220860362816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5463123774523175385863490926176868062521 : Int) * 1 * (5017508891946867004220860362816800000000 : Int) = (5463123774523175385863490926176868062521 : Int) * 156797152873339593881901886338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK) = N3.frac (5463123774523175385863490926176868062521) (5017508891946867004220860362816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5017508891946867004220860362816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197161428793 : Int) * 5017508891946867004220860362816800000000 ≤ (5463123774523175385863490926176868062521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3048212534111053885033393795929648183296 rfl
  have hInt18 : (5463123774523175385863490926176868062521 : Int) * 1099511627776 < ((1197161428793 : Int)+1) * 5017508891946867004220860362816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969296357835813119187466566887151816703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK)) = N3.frac (1197161428793) 1099511627776 := root129_rdn_cert (1197161428793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F03LogDown = N3.frac (1197161428793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197161428793 : Int) * 1099511627776 = (1197161428793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK)) = q11EdgeS001G014082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F03LogUp_exact : rup (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK) = q11EdgeS001G014082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogArgument = N3.frac (5463123774523175385863490926176868062521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5017508891946867004220860362816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5463123774523175385863490926176868062521 : Int) * 1 * (5017508891946867004220860362816800000000 : Int) = (5463123774523175385863490926176868062521 : Int) * 156797152873339593881901886338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK) = N3.frac (5463123774523175385863490926176868062521) (5017508891946867004220860362816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5017508891946867004220860362816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197161428794 : Int)-1) * 5017508891946867004220860362816800000000 < (5463123774523175385863490926176868062521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3048212534111053885033393795929648183295 rfl
  have hInt18 : (5463123774523175385863490926176868062521 : Int) * 1099511627776 ≤ (1197161428794 : Int) * 5017508891946867004220860362816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1969296357835813119187466566887151816704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK)) = N3.frac (1197161428794) 1099511627776 := root129_rup_cert (1197161428794 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F03LogUp = N3.frac (598580714397) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197161428794 : Int) * 549755813888 = (598580714397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082F03LogArgument / pow2z q11EdgeS001G014082F03LogK)) = q11EdgeS001G014082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F03LogY_exact : logCoordinate q11EdgeS001G014082F03LogDown = q11EdgeS001G014082F03LogY := by
  have hBridge1 : q11EdgeS001G014082F03LogDown = N3.frac (1197161428793) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197161428793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97649801017 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082F03LogDown - (1 : Rat)) = N3.frac (97649801017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197161428793 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296673056569 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082F03LogDown + (1 : Rat)) = N3.frac (2296673056569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97649801017 : Int) * 1099511627776 * (2296673056569 : Int) = (97649801017 : Int) * 1099511627776 * (2296673056569 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082F03LogDown - (1 : Rat)) / (q11EdgeS001G014082F03LogDown + (1 : Rat))) = N3.frac (97649801017) (2296673056569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082F03LogDown = ((q11EdgeS001G014082F03LogDown - (1 : Rat)) / (q11EdgeS001G014082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082F03LogDown = N3.frac (97649801017) (2296673056569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt23 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97649801017 : Int) * 2296673056569 = (97649801017 : Int) * 2296673056569 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082F03LogDown = q11EdgeS001G014082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082F03LogH0 : Rat := ((524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164 : Rat) / 523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795)
def q11EdgeS001G014082F03LogH1 : Rat := ((33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721 : Rat) / 99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595)
def q11EdgeS001G014082F03LogH2 : Rat := ((3771600988250635373589561929213334648935920411060585890439702436343932022304 : Rat) / 18833651408017990171774641871360043643298662702635183189877620859202207090395)
def q11EdgeS001G014082F03LogH3 : Rat := ((102159614165558252356837965694846573640071914984605 : Rat) / 714111739220289263623405546407740748607905551495439)
def q11EdgeS001G014082F03LogH4 : Rat := ((2152133250711772631951036 : Rat) / 19340592805489974604856457)
def q11EdgeS001G014082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F03LogP1 : Rat := ((9535483638659694234289 : Rat) / 5274707128769993074051761)
def q11EdgeS001G014082F03LogP2 : Rat := ((90925448223146722198726592609518150023335521 : Rat) / 27822535294296984297015800509392496699009307201121)
def q11EdgeS001G014082F03LogP3 : Rat := ((867018123869614736342241700770541180613943301032597552007829879569 : Rat) / 146755725257283040299542663932675664752976592488066362518526915785991224081)
def q11EdgeS001G014082F03LogP4 : Rat := ((8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441 : Rat) / 774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641)
def q11EdgeS001G014082F03LogP5 : Rat := ((78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449 : Rat) / 4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801)
def q11EdgeS001G014082F03LogP6 : Rat := ((751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761 : Rat) / 21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561)
theorem q11EdgeS001G014082F03LogH6_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 6 0 = q11EdgeS001G014082F03LogH6 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082F03LogH5_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 5 1 = q11EdgeS001G014082F03LogH5 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9535483638659694234289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5274707128769993074051761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH6)) = q11EdgeS001G014082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 5 0 q11EdgeS001G014082F03LogH6 q11EdgeS001G014082F03LogH5 q11EdgeS001G014082F03LogH6_exact hBridge32
theorem q11EdgeS001G014082F03LogH4_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 4 2 = q11EdgeS001G014082F03LogH4 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH4 = N3.frac (2152133250711772631951036) (19340592805489974604856457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58021778416469923814569371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9535483638659694234289 : Int) * (1 : Int) * (58021778416469923814569371 : Int) = (9535483638659694234289 : Int) * 5274707128769993074051761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH5) = N3.frac (9535483638659694234289) (58021778416469923814569371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58021778416469923814569371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19340592805489974604856457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58021778416469923814569371 + (9535483638659694234289 : Int) * 9) * (19340592805489974604856457 : Int) = (2152133250711772631951036 : Int) * 9 * 58021778416469923814569371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH5)) = N3.frac (2152133250711772631951036) (19340592805489974604856457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19340592805489974604856457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19340592805489974604856457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2152133250711772631951036 : Int) * 19340592805489974604856457 = (2152133250711772631951036 : Int) * 19340592805489974604856457 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH5)) = q11EdgeS001G014082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 4 1 q11EdgeS001G014082F03LogH5 q11EdgeS001G014082F03LogH4 q11EdgeS001G014082F03LogH5_exact hBridge32
theorem q11EdgeS001G014082F03LogH3_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 3 3 = q11EdgeS001G014082F03LogH3 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH3 = N3.frac (102159614165558252356837965694846573640071914984605) (714111739220289263623405546407740748607905551495439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F03LogH4 = N3.frac (2152133250711772631951036) (19340592805489974604856457) := rfl
  have hInt19 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19340592805489974604856457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102015962745755609089057935201105821229700793070777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9535483638659694234289 : Int) * (2152133250711772631951036 : Int) * (102015962745755609089057935201105821229700793070777 : Int) = (20521631400377609682861499105821772910160273404 : Int) * 5274707128769993074051761 * 19340592805489974604856457 := rfl
  have hBridge23 : ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH4) = N3.frac (20521631400377609682861499105821772910160273404) (102015962745755609089057935201105821229700793070777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102015962745755609089057935201105821229700793070777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714111739220289263623405546407740748607905551495439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102015962745755609089057935201105821229700793070777 + (20521631400377609682861499105821772910160273404 : Int) * 7) * (714111739220289263623405546407740748607905551495439 : Int) = (102159614165558252356837965694846573640071914984605 : Int) * 7 * 102015962745755609089057935201105821229700793070777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH4)) = N3.frac (102159614165558252356837965694846573640071914984605) (714111739220289263623405546407740748607905551495439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714111739220289263623405546407740748607905551495439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714111739220289263623405546407740748607905551495439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102159614165558252356837965694846573640071914984605 : Int) * 714111739220289263623405546407740748607905551495439 = (102159614165558252356837965694846573640071914984605 : Int) * 714111739220289263623405546407740748607905551495439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH4)) = q11EdgeS001G014082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 3 2 q11EdgeS001G014082F03LogH4 q11EdgeS001G014082F03LogH3 q11EdgeS001G014082F03LogH4_exact hBridge32
theorem q11EdgeS001G014082F03LogH2_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 2 4 = q11EdgeS001G014082F03LogH2 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH2 = N3.frac (3771600988250635373589561929213334648935920411060585890439702436343932022304) (18833651408017990171774641871360043643298662702635183189877620859202207090395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F03LogH3 = N3.frac (102159614165558252356837965694846573640071914984605) (714111739220289263623405546407740748607905551495439) := rfl
  have hInt19 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (714111739220289263623405546407740748607905551495439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3766730281603598034354928374272008728659732540527036637975524171840441418079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9535483638659694234289 : Int) * (102159614165558252356837965694846573640071914984605 : Int) * (3766730281603598034354928374272008728659732540527036637975524171840441418079 : Int) = (974141329407467846926710988265184055237574106709850492835652900698120845 : Int) * 5274707128769993074051761 * 714111739220289263623405546407740748607905551495439 := rfl
  have hBridge23 : ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH3) = N3.frac (974141329407467846926710988265184055237574106709850492835652900698120845) (3766730281603598034354928374272008728659732540527036637975524171840441418079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3766730281603598034354928374272008728659732540527036637975524171840441418079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18833651408017990171774641871360043643298662702635183189877620859202207090395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3766730281603598034354928374272008728659732540527036637975524171840441418079 + (974141329407467846926710988265184055237574106709850492835652900698120845 : Int) * 5) * (18833651408017990171774641871360043643298662702635183189877620859202207090395 : Int) = (3771600988250635373589561929213334648935920411060585890439702436343932022304 : Int) * 5 * 3766730281603598034354928374272008728659732540527036637975524171840441418079 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH3)) = N3.frac (3771600988250635373589561929213334648935920411060585890439702436343932022304) (18833651408017990171774641871360043643298662702635183189877620859202207090395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18833651408017990171774641871360043643298662702635183189877620859202207090395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18833651408017990171774641871360043643298662702635183189877620859202207090395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3771600988250635373589561929213334648935920411060585890439702436343932022304 : Int) * 18833651408017990171774641871360043643298662702635183189877620859202207090395 = (3771600988250635373589561929213334648935920411060585890439702436343932022304 : Int) * 18833651408017990171774641871360043643298662702635183189877620859202207090395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH3)) = q11EdgeS001G014082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 2 3 q11EdgeS001G014082F03LogH3 q11EdgeS001G014082F03LogH2 q11EdgeS001G014082F03LogH3_exact hBridge32
theorem q11EdgeS001G014082F03LogH1_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 1 5 = q11EdgeS001G014082F03LogH1 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH1 = N3.frac (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721) (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F03LogH2 = N3.frac (3771600988250635373589561929213334648935920411060585890439702436343932022304) (18833651408017990171774641871360043643298662702635183189877620859202207090395) := rfl
  have hInt19 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18833651408017990171774641871360043643298662702635183189877620859202207090395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9535483638659694234289 : Int) * (3771600988250635373589561929213334648935920411060585890439702436343932022304 : Int) * (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) = (35964039515016667273954923691999370266602279611496545629183502542727637083532961062057304549581856 : Int) * 5274707128769993074051761 * 18833651408017990171774641871360043643298662702635183189877620859202207090395 := rfl
  have hBridge23 : ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH2) = N3.frac (35964039515016667273954923691999370266602279611496545629183502542727637083532961062057304549581856) (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 + (35964039515016667273954923691999370266602279611496545629183502542727637083532961062057304549581856 : Int) * 3) * (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) = (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721 : Int) * 3 * 99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH2)) = N3.frac (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721) (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721 : Int) * 99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 = (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721 : Int) * 99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH2)) = q11EdgeS001G014082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 1 4 q11EdgeS001G014082F03LogH2 q11EdgeS001G014082F03LogH1 q11EdgeS001G014082F03LogH2_exact hBridge32
theorem q11EdgeS001G014082F03LogH0_exact : hsum (q11EdgeS001G014082F03LogY ^ 2) 0 6 = q11EdgeS001G014082F03LogH0 := by
  have hBridge1 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt2 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge6 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge8 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F03LogH0 = N3.frac (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164) (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F03LogH1 = N3.frac (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721) (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595) := rfl
  have hInt19 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9535483638659694234289 : Int) * (33149962487062186752131520596594347696519070744291066268544269795473881243521376625719059759694893721 : Int) * (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) = (316100924917564107583062039631458724302032129301952523638618514993569469563376953042623498018421788620949392255538328999369 : Int) * 5274707128769993074051761 * 99341995342641510254572697018707044978757405394038709168745258878793460819313530993971007365435935595 := rfl
  have hBridge23 : ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH1) = N3.frac (316100924917564107583062039631458724302032129301952523638618514993569469563376953042623498018421788620949392255538328999369) (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 + (316100924917564107583062039631458724302032129301952523638618514993569469563376953042623498018421788620949392255538328999369 : Int) * 1) * (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) = (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164 : Int) * 1 * 523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH1)) = N3.frac (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164) (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164 : Int) * 523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 = (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164 : Int) * 523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F03LogY ^ 2) * q11EdgeS001G014082F03LogH1)) = q11EdgeS001G014082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 0 5 q11EdgeS001G014082F03LogH1 q11EdgeS001G014082F03LogH0 q11EdgeS001G014082F03LogH1_exact hBridge32
theorem q11EdgeS001G014082F03LogP0_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F03LogP0 := by
  have hBridge1 : q11EdgeS001G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082F03LogP1_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F03LogP1 := by
  have hBridge1 : q11EdgeS001G014082F03LogP1 = N3.frac (9535483638659694234289) (5274707128769993074051761) := rfl
  have hBridge2 : q11EdgeS001G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt4 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge8 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge10 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9535483638659694234289 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 1 * 5274707128769993074051761 := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogP0 * (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9535483638659694234289 : Int) * 5274707128769993074051761 = (9535483638659694234289 : Int) * 5274707128769993074051761 := rfl
  have hBridge19 : (q11EdgeS001G014082F03LogP0 * (q11EdgeS001G014082F03LogY ^ 2)) = q11EdgeS001G014082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 0 q11EdgeS001G014082F03LogP0 q11EdgeS001G014082F03LogP1 q11EdgeS001G014082F03LogP0_exact hBridge19
theorem q11EdgeS001G014082F03LogP2_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F03LogP2 := by
  have hBridge1 : q11EdgeS001G014082F03LogP2 = N3.frac (90925448223146722198726592609518150023335521) (27822535294296984297015800509392496699009307201121) := rfl
  have hBridge2 : q11EdgeS001G014082F03LogP1 = N3.frac (9535483638659694234289) (5274707128769993074051761) := rfl
  have hBridge3 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt4 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge8 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge10 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge9.trans hBridge8
  have hInt11 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27822535294296984297015800509392496699009307201121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9535483638659694234289 : Int) * (9535483638659694234289 : Int) * (27822535294296984297015800509392496699009307201121 : Int) = (90925448223146722198726592609518150023335521 : Int) * 5274707128769993074051761 * 5274707128769993074051761 := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogP1 * (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (90925448223146722198726592609518150023335521) (27822535294296984297015800509392496699009307201121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27822535294296984297015800509392496699009307201121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27822535294296984297015800509392496699009307201121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90925448223146722198726592609518150023335521 : Int) * 27822535294296984297015800509392496699009307201121 = (90925448223146722198726592609518150023335521 : Int) * 27822535294296984297015800509392496699009307201121 := rfl
  have hBridge19 : (q11EdgeS001G014082F03LogP1 * (q11EdgeS001G014082F03LogY ^ 2)) = q11EdgeS001G014082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 1 q11EdgeS001G014082F03LogP1 q11EdgeS001G014082F03LogP2 q11EdgeS001G014082F03LogP1_exact hBridge19
theorem q11EdgeS001G014082F03LogP3_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F03LogP3 := by
  have hBridge1 : q11EdgeS001G014082F03LogP3 = N3.frac (867018123869614736342241700770541180613943301032597552007829879569) (146755725257283040299542663932675664752976592488066362518526915785991224081) := rfl
  have hBridge2 : q11EdgeS001G014082F03LogP2 = N3.frac (90925448223146722198726592609518150023335521) (27822535294296984297015800509392496699009307201121) := rfl
  have hBridge3 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt4 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge8 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge10 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge9.trans hBridge8
  have hInt11 : (27822535294296984297015800509392496699009307201121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146755725257283040299542663932675664752976592488066362518526915785991224081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90925448223146722198726592609518150023335521 : Int) * (9535483638659694234289 : Int) * (146755725257283040299542663932675664752976592488066362518526915785991224081 : Int) = (867018123869614736342241700770541180613943301032597552007829879569 : Int) * 27822535294296984297015800509392496699009307201121 * 5274707128769993074051761 := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogP2 * (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (867018123869614736342241700770541180613943301032597552007829879569) (146755725257283040299542663932675664752976592488066362518526915785991224081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146755725257283040299542663932675664752976592488066362518526915785991224081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146755725257283040299542663932675664752976592488066362518526915785991224081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (867018123869614736342241700770541180613943301032597552007829879569 : Int) * 146755725257283040299542663932675664752976592488066362518526915785991224081 = (867018123869614736342241700770541180613943301032597552007829879569 : Int) * 146755725257283040299542663932675664752976592488066362518526915785991224081 := rfl
  have hBridge19 : (q11EdgeS001G014082F03LogP2 * (q11EdgeS001G014082F03LogY ^ 2)) = q11EdgeS001G014082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 2 q11EdgeS001G014082F03LogP2 q11EdgeS001G014082F03LogP3 q11EdgeS001G014082F03LogP2_exact hBridge19
theorem q11EdgeS001G014082F03LogP4_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F03LogP4 := by
  have hBridge1 : q11EdgeS001G014082F03LogP4 = N3.frac (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441) (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641) := rfl
  have hBridge2 : q11EdgeS001G014082F03LogP3 = N3.frac (867018123869614736342241700770541180613943301032597552007829879569) (146755725257283040299542663932675664752976592488066362518526915785991224081) := rfl
  have hBridge3 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt4 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge8 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge10 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge9.trans hBridge8
  have hInt11 : (146755725257283040299542663932675664752976592488066362518526915785991224081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (867018123869614736342241700770541180613943301032597552007829879569 : Int) * (9535483638659694234289 : Int) * (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 : Int) = (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441 : Int) * 146755725257283040299542663932675664752976592488066362518526915785991224081 * 5274707128769993074051761 := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogP3 * (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441) (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441 : Int) * 774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 = (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441 : Int) * 774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 := rfl
  have hBridge19 : (q11EdgeS001G014082F03LogP3 * (q11EdgeS001G014082F03LogY ^ 2)) = q11EdgeS001G014082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 3 q11EdgeS001G014082F03LogP3 q11EdgeS001G014082F03LogP4 q11EdgeS001G014082F03LogP3_exact hBridge19
theorem q11EdgeS001G014082F03LogP5_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F03LogP5 := by
  have hBridge1 : q11EdgeS001G014082F03LogP5 = N3.frac (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449) (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801) := rfl
  have hBridge2 : q11EdgeS001G014082F03LogP4 = N3.frac (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441) (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641) := rfl
  have hBridge3 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt4 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge8 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge10 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge9.trans hBridge8
  have hInt11 : (774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8267437134580135421095980553103513179585046367089299838701076329618211178956846540341441 : Int) * (9535483638659694234289 : Int) * (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 : Int) = (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449 : Int) * 774093470202401378607059976769145805029278483589912019496716302951637357033611929823150706743656641 * 5274707128769993074051761 := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogP4 * (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449) (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449 : Int) * 4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 = (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449 : Int) * 4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 := rfl
  have hBridge19 : (q11EdgeS001G014082F03LogP4 * (q11EdgeS001G014082F03LogY ^ 2)) = q11EdgeS001G014082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 4 q11EdgeS001G014082F03LogP4 q11EdgeS001G014082F03LogP5 q11EdgeS001G014082F03LogP4_exact hBridge19
theorem q11EdgeS001G014082F03LogP6_exact : (q11EdgeS001G014082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F03LogP6 := by
  have hBridge1 : q11EdgeS001G014082F03LogP6 = N3.frac (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761) (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561) := rfl
  have hBridge2 : q11EdgeS001G014082F03LogP5 = N3.frac (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449) (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801) := rfl
  have hBridge3 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hInt4 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge8 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge10 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge9.trans hBridge8
  have hInt11 : (4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78834011530436465917714249271814579512405822092413537206701689380840585241399328488914554417046983669109870449 : Int) * (9535483638659694234289 : Int) * (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 : Int) = (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761 : Int) * 4083116345610908765180228262394362235632156664314986513727779850643730961473089836256634884684020229217633858735862845394801 * 5274707128769993074051761 := rfl
  have hBridge15 : (q11EdgeS001G014082F03LogP5 * (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761) (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761 : Int) * 21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 = (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761 : Int) * 21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 := rfl
  have hBridge19 : (q11EdgeS001G014082F03LogP5 * (q11EdgeS001G014082F03LogY ^ 2)) = q11EdgeS001G014082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03LogY ^ 2) 5 q11EdgeS001G014082F03LogP5 q11EdgeS001G014082F03LogP6 q11EdgeS001G014082F03LogP5_exact hBridge19
def q11EdgeS001G014082F03LogPositive : QI := ⟨((1952085629547 : Rat) / 549755813888), ((488021407387 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082F03LogPositive_exact : logPos q11EdgeS001G014082F03LogArgument q11EdgeS001G014082F03LogK = q11EdgeS001G014082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082F03LogArgument q11EdgeS001G014082F03LogK q11EdgeS001G014082F03LogDown q11EdgeS001G014082F03LogUp q11EdgeS001G014082F03LogY q11EdgeS001G014082F03LogH0 q11EdgeS001G014082F03LogP6 q11EdgeS001G014082F03LogPositive
    q11EdgeS001G014082F03LogDown_exact q11EdgeS001G014082F03LogUp_exact q11EdgeS001G014082F03LogY_exact q11EdgeS001G014082F03LogH0_exact q11EdgeS001G014082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03LogDown = N3.frac (1197161428793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082F03LogUp = N3.frac (598580714397) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082F03LogY = N3.frac (97649801017) (2296673056569) := rfl
  have hBridge7 : q11EdgeS001G014082F03LogH0 = N3.frac (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164) (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795) := rfl
  have hBridge8 : q11EdgeS001G014082F03LogP6 = N3.frac (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761) (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197161428793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197161428792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296673056569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296673056568 rfl
  have hInt15 : (0 : Int) * 2296673056569 ≤ (97649801017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97649801017 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G014082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97649801017 : Int) * (524316031944984188972379022380241278963762137383058555118703699347605709525276572605977433699134351204883961263357936821332164 : Int) * (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) = (51199356189450721544363937244535550603260960669174285014200943056275490250516358846865449545512779640306313015941638463850743295462010788 : Int) * 2296673056569 * 523999931020066624864795960340609820239460105253756602595065080832612140055713195652934810201115929416263011871102398492332795 := rfl
  have hBridge21 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0) = N3.frac (51199356189450721544363937244535550603260960669174285014200943056275490250516358846865449545512779640306313015941638463850743295462010788) (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51199356189450721544363937244535550603260960669174285014200943056275490250516358846865449545512779640306313015941638463850743295462010788 : Int) * (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) = (102398712378901443088727874489071101206521921338348570028401886112550980501032717693730899091025559280612626031883276927701486590924021576 : Int) * 1 * 1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) = N3.frac (102398712378901443088727874489071101206521921338348570028401886112550980501032717693730899091025559280612626031883276927701486590924021576) (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49464005471545625793620308017494829318933858217438280066515054493374396133287868216402271556540950199361752412425951868187814649417320598106710779458977242021209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97649801017 : Int) * (751720427118386602629410359692391084864869929439171273745688491261476834151043929418231562254185411454951808350869737190065043625761 : Int) * (49464005471545625793620308017494829318933858217438280066515054493374396133287868216402271556540950199361752412425951868187814649417320598106710779458977242021209 : Int) = (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * 2296673056569 * 21537242895791143284921764453518431203680159716448673828067828860880667514325891234190035033130471081518411111207800900813361541371484562348754294561 := rfl
  have hBridge31 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) = N3.frac (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937) (49464005471545625793620308017494829318933858217438280066515054493374396133287868216402271556540950199361752412425951868187814649417320598106710779458977242021209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296673056569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97649801017 : Int) * (97649801017 : Int) * (5274707128769993074051761 : Int) = (9535483638659694234289 : Int) * 2296673056569 * 2296673056569 := rfl
  have hBridge36 : (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) = N3.frac (9535483638659694234289) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G014082F03LogY ^ 2) = (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogY) := pow_two q11EdgeS001G014082F03LogY
  have hBridge38 : (q11EdgeS001G014082F03LogY ^ 2) = N3.frac (9535483638659694234289) (5274707128769993074051761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5274707128769993074051761 - (9535483638659694234289 : Int) * 1) * (5274707128769993074051761 : Int) = (5265171645131333379817472 : Int) * 1 * 5274707128769993074051761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2)) = N3.frac (5265171645131333379817472) (5274707128769993074051761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49464005471545625793620308017494829318933858217438280066515054493374396133287868216402271556540950199361752412425951868187814649417320598106710779458977242021209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5274707128769993074051761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49374585679439275450687122644148486162983808088652903297137191396816831780423856597699400114853746882889646172354832629514312850428335827921533414146880955219968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5265171645131333379817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * 5274707128769993074051761 * (49374585679439275450687122644148486162983808088652903297137191396816831780423856597699400114853746882889646172354832629514312850428335827921533414146880955219968 : Int) = (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * 49464005471545625793620308017494829318933858217438280066515054493374396133287868216402271556540950199361752412425951868187814649417320598106710779458977242021209 * (5265171645131333379817472 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))) = N3.frac (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937) (49374585679439275450687122644148486162983808088652903297137191396816831780423856597699400114853746882889646172354832629514312850428335827921533414146880955219968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49374585679439275450687122644148486162983808088652903297137191396816831780423856597699400114853746882889646172354832629514312850428335827921533414146880955219968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * (24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 : Int) = (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * 1 * 49374585679439275450687122644148486162983808088652903297137191396816831780423856597699400114853746882889646172354832629514312850428335827921533414146880955219968 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2)))) = N3.frac (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937) (24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G014082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G014082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G014082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G014082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598580714397 : Int) * 1099511627776 - (1197161428793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G014082F03LogUp - q11EdgeS001G014082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197161428793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197161428793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197161428793 : Int) = (1 : Int) * 1099511627776 * (1197161428793 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G014082F03LogUp - q11EdgeS001G014082F03LogDown) / q11EdgeS001G014082F03LogDown) = N3.frac (1) (1197161428793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((102398712378901443088727874489071101206521921338348570028401886112550980501032717693730899091025559280612626031883276927701486590924021576 : Int) * 24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 - (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * 1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355) * (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 : Int) = (73520017761184189710725867171944528860707846886617386924425168368225132566703017056583362023681896739310455943307568177146394479226202718326502048309243863915733 : Int) * 1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 * 24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) = N3.frac (73520017761184189710725867171944528860707846886617386924425168368225132566703017056583362023681896739310455943307568177146394479226202718326502048309243863915733) (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G014082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((73520017761184189710725867171944528860707846886617386924425168368225132566703017056583362023681896739310455943307568177146394479226202718326502048309243863915733 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440) * (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 : Int) = (58519502974993284484228072668689794589159826128548341029560403495369194738913805080319960690751790881866345976999646223336377594343117013985202173699352087385488978177177076673 : Int) * 864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogK : Rat) * L2.lo)) = N3.frac (58519502974993284484228072668689794589159826128548341029560403495369194738913805080319960690751790881866345976999646223336377594343117013985202173699352087385488978177177076673) (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (78550477217289756398820422388418046168383331050129618881809168131299505105219771859976318364540051859142618910564506456045497716590534271693348613415492428759040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((102398712378901443088727874489071101206521921338348570028401886112550980501032717693730899091025559280612626031883276927701486590924021576 : Int) * 24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 + (73405350128524702448840570616000386765999308943321905286648917433350156172404549830516104626150253404000316544786748755496936219342985865198937 : Int) * 1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355) * (78550477217289756398820422388418046168383331050129618881809168131299505105219771859976318364540051859142618910564506456045497716590534271693348613415492428759040 : Int) = (6683637978289472259009125106243063661777071818785860049488799490978045693829748853735844917454580443221616343075027859742595692208965054828367036574386766167393 : Int) * 1203456523217801573402254434599992058186778479439479631851573156591314379158211143011452514239896803227164031411622677388973017603808880355 * 24687292839719637725343561322074243081491904044326451648568595698408415890211928298849700057426873441444823086177416314757156425214167913960766707073440477609984 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) = N3.frac (6683637978289472259009125106243063661777071818785860049488799490978045693829748853735844917454580443221616343075027859742595692208965054828367036574386766167393) (78550477217289756398820422388418046168383331050129618881809168131299505105219771859976318364540051859142618910564506456045497716590534271693348613415492428759040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (78550477217289756398820422388418046168383331050129618881809168131299505105219771859976318364540051859142618910564506456045497716590534271693348613415492428759040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197161428793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6683637978289472259009125106243063661777071818785860049488799490978045693829748853735844917454580443221616343075027859742595692208965054828367036574386766167393 : Int) * 1197161428793 + (1 : Int) * 78550477217289756398820422388418046168383331050129618881809168131299505105219771859976318364540051859142618910564506456045497716590534271693348613415492428759040) * (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 : Int) = (73520017761905948180446294647956438490356054626644615442360446254265150132979998818336984773357925064824345275722701672119944420717596529711222823280107198063403 : Int) * 78550477217289756398820422388418046168383331050129618881809168131299505105219771859976318364540051859142618910564506456045497716590534271693348613415492428759040 * 1197161428793 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogUp - q11EdgeS001G014082F03LogDown) / q11EdgeS001G014082F03LogDown)) = N3.frac (73520017761905948180446294647956438490356054626644615442360446254265150132979998818336984773357925064824345275722701672119944420717596529711222823280107198063403) (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G014082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((73520017761905948180446294647956438490356054626644615442360446254265150132979998818336984773357925064824345275722701672119944420717596529711222823280107198063403 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440) * (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 : Int) = (58519502975007050934614896393874480224375267469402799286419159772335235285422145649033627521395694915104043327357938542581265785214783763299838845707548779262678694015377685567 : Int) * 864055249390187320387024646272598507852216641551425807699900849444294556157417490459739502009940570450568808016209571016500474882495876988626834747570416716349440 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogUp - q11EdgeS001G014082F03LogDown) / q11EdgeS001G014082F03LogDown)) + ((q11EdgeS001G014082F03LogK : Rat) * L2.hi)) = N3.frac (58519502975007050934614896393874480224375267469402799286419159772335235285422145649033627521395694915104043327357938542581265785214783763299838845707548779262678694015377685567) (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904171259094 : Int) * 16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 ≤ (58519502974993284484228072668689794589159826128548341029560403495369194738913805080319960690751790881866345976999646223336377594343117013985202173699352087385488978177177076673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4538753867428166769637559353995077613306121185379496436628678901411654012588433170389632257683479699319075442897651911366213277877978807295446867151988490094908905323388469248 rfl
  have hInt114 : (58519502974993284484228072668689794589159826128548341029560403495369194738913805080319960690751790881866345976999646223336377594343117013985202173699352087385488978177177076673 : Int) * 1099511627776 < ((3904171259094 : Int)+1) * 16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11941792118560208329297084320332744268030408385227227495635665303382172208065434369201956754652117729013612087929099244801779788575876268323808861523289538705091094676611530751 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogK : Rat) * L2.lo))) = N3.frac (3904171259094) 1099511627776 := root129_rdn_cert (3904171259094 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904171259096 : Int)-1) * 16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 < (58519502975007050934614896393874480224375267469402799286419159772335235285422145649033627521395694915104043327357938542581265785214783763299838845707548779262678694015377685567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3194580154953890610892704682241712865099040320187403110153070661619999658875961049815885042060103489474552664656166667624312068574823353431950638743892006921748633199671508991 rfl
  have hInt118 : (58519502975007050934614896393874480224375267469402799286419159772335235285422145649033627521395694915104043327357938542581265785214783763299838845707548779262678694015377685567 : Int) * 1099511627776 ≤ (3904171259096 : Int) * 16480545985988375098934643674327821881336529570606723932264344204793826220653867539591589012335597428332687530826751156167993066453855075619255728675278028800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13285965831034484488041938992086109016237489250419320822111273543173826561777906489775703970275493938858134866170584488543680997879031722187305089931386021878251366800328491008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogUp - q11EdgeS001G014082F03LogDown) / q11EdgeS001G014082F03LogDown)) + ((q11EdgeS001G014082F03LogK : Rat) * L2.hi))) = N3.frac (3904171259096) 1099511627776 := root129_rup_cert (3904171259096 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G014082F03LogPositive.lo = N3.frac (1952085629547) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G014082F03LogPositive.hi = N3.frac (488021407387) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904171259094 : Int) * 549755813888 = (1952085629547 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogK : Rat) * L2.lo))) = q11EdgeS001G014082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904171259096 : Int) * 137438953472 = (488021407387 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F03LogY * q11EdgeS001G014082F03LogP6) / ((1 : Rat) - (q11EdgeS001G014082F03LogY ^ 2))))) + ((q11EdgeS001G014082F03LogUp - q11EdgeS001G014082F03LogDown) / q11EdgeS001G014082F03LogDown)) + ((q11EdgeS001G014082F03LogK : Rat) * L2.hi))) = q11EdgeS001G014082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G014082F03LogValue : QI := ⟨((1952085629547 : Rat) / 549755813888), ((488021407387 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082F03LogValue_exact : logI q11EdgeS001G014082F03LogArgument = q11EdgeS001G014082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082F03LogArgument q11EdgeS001G014082F03LogK q11EdgeS001G014082F03LogPositive q11EdgeS001G014082F03LogValue q11EdgeS001G014082F03LogK_exact q11EdgeS001G014082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03LogArgument = N3.frac (5463123774523175385863490926176868062521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (5463123774523175385863490926176868062521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5463123774523175385863490926176868062520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F03LogPositive.lo = N3.frac (1952085629547) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G014082F03LogPositive.hi = N3.frac (488021407387) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G014082F03LogValue.lo = N3.frac (1952085629547) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G014082F03LogValue.hi = N3.frac (488021407387) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952085629547 : Int) * 549755813888 = (1952085629547 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G014082F03LogPositive.lo = q11EdgeS001G014082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (488021407387 : Int) * 137438953472 = (488021407387 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G014082F03LogPositive.hi = q11EdgeS001G014082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082F03AtanMagnitude : Rat := ((24634416679165308487 : Rat) / 399083452500000000)
def q11EdgeS001G014082F03AtanReduced : Rat := ((399083452500000000 : Rat) / 24634416679165308487)
def q11EdgeS001G014082F03AtanRatio : Rat := ((399083452500000000 : Rat) / 24634416679165308487)
def q11EdgeS001G014082F03AtanDown : Rat := ((278317997 : Rat) / 17179869184)
def q11EdgeS001G014082F03AtanUp : Rat := ((17812351809 : Rat) / 1099511627776)
def q11EdgeS001G014082F03AtanIndex : Nat := 0
theorem q11EdgeS001G014082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082F03AtanArgument = q11EdgeS001G014082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082F03AtanArgument = N3.frac (24634416679165308487) (399083452500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt5 : (0 : Int) * 399083452500000000 ≤ (24634416679165308487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24634416679165308487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082F03AtanMagnitude = N3.frac (24634416679165308487) (399083452500000000) := rfl
  have hInt8 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24634416679165308487 : Int) * 399083452500000000 = (24634416679165308487 : Int) * 399083452500000000 := rfl
  have hBridge11 : q11EdgeS001G014082F03AtanArgument = q11EdgeS001G014082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082F03AtanMagnitude = q11EdgeS001G014082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G014082F03AtanMagnitude = N3.frac (24634416679165308487) (399083452500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt5 : (1 : Int) * 399083452500000000 < (24634416679165308487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24235333226665308486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399083452500000000 * (24634416679165308487 : Int) = (399083452500000000 : Int) * 1 * (24634416679165308487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082F03AtanMagnitude) = N3.frac (399083452500000000) (24634416679165308487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082F03AtanReduced = N3.frac (399083452500000000) (24634416679165308487) := rfl
  have hInt14 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399083452500000000 : Int) * 24634416679165308487 = (399083452500000000 : Int) * 24634416679165308487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082F03AtanMagnitude) = q11EdgeS001G014082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082F03AtanIndex_exact : atIdx q11EdgeS001G014082F03AtanReduced = q11EdgeS001G014082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G014082F03AtanReduced = N3.frac (399083452500000000) (24634416679165308487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24634416679165308487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24634416679165308486 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399083452500000000 : Int) * 8 < (1 : Int) * 24634416679165308487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21441749059165308486 rfl
  have hBridge13 : q11EdgeS001G014082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082F03AtanIndex]
theorem q11EdgeS001G014082F03AtanRatio_exact : (q11EdgeS001G014082F03AtanReduced - (q11EdgeS001G014082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082F03AtanReduced * ((q11EdgeS001G014082F03AtanIndex : Rat) / 4)) = q11EdgeS001G014082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G014082F03AtanReduced = N3.frac (399083452500000000) (24634416679165308487) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399083452500000000 : Int) * 1 - (0 : Int) * 24634416679165308487) * (24634416679165308487 : Int) = (399083452500000000 : Int) * 24634416679165308487 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082F03AtanReduced - ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (399083452500000000) (24634416679165308487) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399083452500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24634416679165308487 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082F03AtanReduced * ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082F03AtanReduced * ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399083452500000000 : Int) * 1 * (24634416679165308487 : Int) = (399083452500000000 : Int) * 24634416679165308487 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F03AtanReduced - ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F03AtanReduced * ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399083452500000000) (24634416679165308487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082F03AtanRatio = N3.frac (399083452500000000) (24634416679165308487) := rfl
  have hInt35 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24634416679165308487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399083452500000000 : Int) * 24634416679165308487 = (399083452500000000 : Int) * 24634416679165308487 := rfl
  have hBridge38 : ((q11EdgeS001G014082F03AtanReduced - ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F03AtanReduced * ((q11EdgeS001G014082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082F03AtanDown_exact : rdn q11EdgeS001G014082F03AtanRatio = q11EdgeS001G014082F03AtanDown := by
  have hBridge1 : q11EdgeS001G014082F03AtanRatio = N3.frac (399083452500000000) (24634416679165308487) := rfl
  have hInt2 : 0 < (24634416679165308487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17812351808 : Int) * 24634416679165308487 ≤ (399083452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2585438080707805504 rfl
  have hInt4 : (399083452500000000 : Int) * 1099511627776 < ((17812351808 : Int)+1) * 24634416679165308487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22048978598457502982 rfl
  have hBridge5 : (rdn q11EdgeS001G014082F03AtanRatio) = N3.frac (17812351808) 1099511627776 := root129_rdn_cert (17812351808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17812351808 : Int) * 17179869184 = (278317997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082F03AtanRatio) = q11EdgeS001G014082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082F03AtanUp_exact : rup q11EdgeS001G014082F03AtanRatio = q11EdgeS001G014082F03AtanUp := by
  have hBridge1 : q11EdgeS001G014082F03AtanRatio = N3.frac (399083452500000000) (24634416679165308487) := rfl
  have hInt2 : 0 < (24634416679165308487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17812351809 : Int)-1) * 24634416679165308487 < (399083452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2585438080707805503 rfl
  have hInt4 : (399083452500000000 : Int) * 1099511627776 ≤ (17812351809 : Int) * 24634416679165308487 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22048978598457502983 rfl
  have hBridge5 : (rup q11EdgeS001G014082F03AtanRatio) = N3.frac (17812351809) 1099511627776 := root129_rup_cert (17812351809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F03AtanUp = N3.frac (17812351809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17812351809 : Int) * 1099511627776 = (17812351809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082F03AtanRatio) = q11EdgeS001G014082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082F03AtanH0 : Rat := ((7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS001G014082F03AtanH1 : Rat := ((8763395747315722447805970493574350040009685564110693292990365568121274515717389251483 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS001G014082F03AtanH2 : Rat := ((17814389557035033663921245232004874448192973432445077512936187933 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS001G014082F03AtanH3 : Rat := ((8622356278564607728630433090546919803251759 : Rat) / (693 * 2 ^ 136))
def q11EdgeS001G014082F03AtanH4 : Rat := ((3245929808805794256335 : Rat) / (99 * 2 ^ 68))
def q11EdgeS001G014082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F03AtanP1 : Rat := ((77460907454092009 : Rat) / (1 * 2 ^ 68))
def q11EdgeS001G014082F03AtanP2 : Rat := ((6000192183611406963383878637656081 : Rat) / (1 * 2 ^ 136))
def q11EdgeS001G014082F03AtanP3 : Rat := ((464780331441489441972031691770339277110899872356729 : Rat) / (1 * 2 ^ 204))
def q11EdgeS001G014082F03AtanP4 : Rat := ((36002306240271424054029250134643708830396772653832694729513636278561 : Rat) / (1 * 2 ^ 272))
def q11EdgeS001G014082F03AtanP5 : Rat := ((2788771311811544002684810373944440546250325421644588321497395834613998405454048119049 : Rat) / (1 * 2 ^ 340))
def q11EdgeS001G014082F03AtanP6 : Rat := ((216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS001G014082F03AtanH6_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 6 0 = q11EdgeS001G014082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082F03AtanH5_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 5 1 = q11EdgeS001G014082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-77460907454092009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH6)) = q11EdgeS001G014082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F03AtanDown ^ 2) 5 0 q11EdgeS001G014082F03AtanH6 q11EdgeS001G014082F03AtanH5 q11EdgeS001G014082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_664f846329452287 : q11EdgeS001G014082F03AtanH4 = N3.frac (3245929808805794256335) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanH4_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 4 2 = q11EdgeS001G014082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH4 = N3.frac (3245929808805794256335) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_664f846329452287
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-77460907454092009 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-77460907454092009 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH5) = N3.frac (-77460907454092009) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-77460907454092009 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3245929808805794256335 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH5)) = N3.frac (3245929808805794256335) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3245929808805794256335 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3245929808805794256335 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH5)) = q11EdgeS001G014082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F03AtanDown ^ 2) 4 1 q11EdgeS001G014082F03AtanH5 q11EdgeS001G014082F03AtanH4 q11EdgeS001G014082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30b9f3afbc2ad7f0 : q11EdgeS001G014082F03AtanH3 = N3.frac (8622356278564607728630433090546919803251759) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanH3_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 3 3 = q11EdgeS001G014082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH3 = N3.frac (8622356278564607728630433090546919803251759) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_30b9f3afbc2ad7f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F03AtanH4 = N3.frac (3245929808805794256335) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_664f846329452287
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-77460907454092009 : Int) * (3245929808805794256335 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-251432668522384197904708600544821127015 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH4) = N3.frac (-251432668522384197904708600544821127015) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-251432668522384197904708600544821127015 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8622356278564607728630433090546919803251759 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH4)) = N3.frac (8622356278564607728630433090546919803251759) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8622356278564607728630433090546919803251759 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8622356278564607728630433090546919803251759 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH4)) = q11EdgeS001G014082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F03AtanDown ^ 2) 3 2 q11EdgeS001G014082F03AtanH4 q11EdgeS001G014082F03AtanH3 q11EdgeS001G014082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f77dd9142ed80464 : q11EdgeS001G014082F03AtanH2 = N3.frac (17814389557035033663921245232004874448192973432445077512936187933) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanH2_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 2 4 = q11EdgeS001G014082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH2 = N3.frac (17814389557035033663921245232004874448192973432445077512936187933) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_f77dd9142ed80464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F03AtanH3 = N3.frac (8622356278564607728630433090546919803251759) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_30b9f3afbc2ad7f0
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-77460907454092009 : Int) * (8622356278564607728630433090546919803251759 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-667895541730102257606089574787297714642672523705888977093831 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH3) = N3.frac (-667895541730102257606089574787297714642672523705888977093831) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-667895541730102257606089574787297714642672523705888977093831 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17814389557035033663921245232004874448192973432445077512936187933 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH3)) = N3.frac (17814389557035033663921245232004874448192973432445077512936187933) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17814389557035033663921245232004874448192973432445077512936187933 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17814389557035033663921245232004874448192973432445077512936187933 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH3)) = q11EdgeS001G014082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F03AtanDown ^ 2) 2 3 q11EdgeS001G014082F03AtanH3 q11EdgeS001G014082F03AtanH2 q11EdgeS001G014082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c33f7cfad389c79 : q11EdgeS001G014082F03AtanH1 = N3.frac (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanH1_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 1 5 = q11EdgeS001G014082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH1 = N3.frac (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_4c33f7cfad389c79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F03AtanH2 = N3.frac (17814389557035033663921245232004874448192973432445077512936187933) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_f77dd9142ed80464
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-77460907454092009 : Int) * (17814389557035033663921245232004874448192973432445077512936187933 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-1379918780828633881445531352073152068360916769076812657459952380422552298297527397 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH2) = N3.frac (-1379918780828633881445531352073152068360916769076812657459952380422552298297527397) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-1379918780828633881445531352073152068360916769076812657459952380422552298297527397 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH2)) = N3.frac (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH2)) = q11EdgeS001G014082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F03AtanDown ^ 2) 1 4 q11EdgeS001G014082F03AtanH2 q11EdgeS001G014082F03AtanH1 q11EdgeS001G014082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43efe2e01a3bc82e : q11EdgeS001G014082F03AtanH0 = N3.frac (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanH0_exact : hsum (-q11EdgeS001G014082F03AtanDown ^ 2) 0 6 = q11EdgeS001G014082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge8 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (-77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F03AtanH0 = N3.frac (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_43efe2e01a3bc82e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F03AtanH1 = N3.frac (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_4c33f7cfad389c79
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-77460907454092009 : Int) * (8763395747315722447805970493574350040009685564110693292990365568121274515717389251483 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-678820586966406656727963398058117609656534733118049448139173474965064928456070627574535636521921699347 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH1) = N3.frac (-678820586966406656727963398058117609656534733118049448139173474965064928456070627574535636521921699347) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-678820586966406656727963398058117609656534733118049448139173474965064928456070627574535636521921699347 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH1)) = N3.frac (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F03AtanDown ^ 2)) * q11EdgeS001G014082F03AtanH1)) = q11EdgeS001G014082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F03AtanDown ^ 2) 0 5 q11EdgeS001G014082F03AtanH1 q11EdgeS001G014082F03AtanH0 q11EdgeS001G014082F03AtanH1_exact hBridge33
theorem q11EdgeS001G014082F03AtanP0_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_37bb986137e870ef : q11EdgeS001G014082F03AtanP1 = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanP1_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP1 = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_37bb986137e870ef
  have hBridge2 : q11EdgeS001G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge10 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (77460907454092009 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03AtanP0 * (q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77460907454092009 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (77460907454092009 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F03AtanP0 * (q11EdgeS001G014082F03AtanDown ^ 2)) = q11EdgeS001G014082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03AtanDown ^ 2) 0 q11EdgeS001G014082F03AtanP0 q11EdgeS001G014082F03AtanP1 q11EdgeS001G014082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08a6007772d4dc51 : q11EdgeS001G014082F03AtanP2 = N3.frac (6000192183611406963383878637656081) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanP2_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP2 = N3.frac (6000192183611406963383878637656081) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_08a6007772d4dc51
  have hBridge2 : q11EdgeS001G014082F03AtanP1 = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_37bb986137e870ef
  have hBridge3 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge10 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77460907454092009 : Int) * (77460907454092009 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (6000192183611406963383878637656081 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03AtanP1 * (q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (6000192183611406963383878637656081) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6000192183611406963383878637656081 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (6000192183611406963383878637656081 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F03AtanP1 * (q11EdgeS001G014082F03AtanDown ^ 2)) = q11EdgeS001G014082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03AtanDown ^ 2) 1 q11EdgeS001G014082F03AtanP1 q11EdgeS001G014082F03AtanP2 q11EdgeS001G014082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d2a7904fe7766547 : q11EdgeS001G014082F03AtanP3 = N3.frac (464780331441489441972031691770339277110899872356729) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanP3_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP3 = N3.frac (464780331441489441972031691770339277110899872356729) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_d2a7904fe7766547
  have hBridge2 : q11EdgeS001G014082F03AtanP2 = N3.frac (6000192183611406963383878637656081) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_08a6007772d4dc51
  have hBridge3 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge10 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6000192183611406963383878637656081 : Int) * (77460907454092009 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (464780331441489441972031691770339277110899872356729 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03AtanP2 * (q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (464780331441489441972031691770339277110899872356729) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464780331441489441972031691770339277110899872356729 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (464780331441489441972031691770339277110899872356729 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F03AtanP2 * (q11EdgeS001G014082F03AtanDown ^ 2)) = q11EdgeS001G014082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03AtanDown ^ 2) 2 q11EdgeS001G014082F03AtanP2 q11EdgeS001G014082F03AtanP3 q11EdgeS001G014082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6af8f00e539933c0 : q11EdgeS001G014082F03AtanP4 = N3.frac (36002306240271424054029250134643708830396772653832694729513636278561) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanP4_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP4 = N3.frac (36002306240271424054029250134643708830396772653832694729513636278561) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_6af8f00e539933c0
  have hBridge2 : q11EdgeS001G014082F03AtanP3 = N3.frac (464780331441489441972031691770339277110899872356729) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_d2a7904fe7766547
  have hBridge3 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge10 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464780331441489441972031691770339277110899872356729 : Int) * (77460907454092009 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (36002306240271424054029250134643708830396772653832694729513636278561 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03AtanP3 * (q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (36002306240271424054029250134643708830396772653832694729513636278561) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36002306240271424054029250134643708830396772653832694729513636278561 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (36002306240271424054029250134643708830396772653832694729513636278561 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F03AtanP3 * (q11EdgeS001G014082F03AtanDown ^ 2)) = q11EdgeS001G014082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03AtanDown ^ 2) 3 q11EdgeS001G014082F03AtanP3 q11EdgeS001G014082F03AtanP4 q11EdgeS001G014082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_204fd5bd26bfe1c4 : q11EdgeS001G014082F03AtanP5 = N3.frac (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanP5_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP5 = N3.frac (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_204fd5bd26bfe1c4
  have hBridge2 : q11EdgeS001G014082F03AtanP4 = N3.frac (36002306240271424054029250134643708830396772653832694729513636278561) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_6af8f00e539933c0
  have hBridge3 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge10 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36002306240271424054029250134643708830396772653832694729513636278561 : Int) * (77460907454092009 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03AtanP4 * (q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F03AtanP4 * (q11EdgeS001G014082F03AtanDown ^ 2)) = q11EdgeS001G014082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03AtanDown ^ 2) 4 q11EdgeS001G014082F03AtanP4 q11EdgeS001G014082F03AtanP5 q11EdgeS001G014082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e1cbcb251e4fcd12 : q11EdgeS001G014082F03AtanP6 = N3.frac (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanP6_exact : (q11EdgeS001G014082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G014082F03AtanP6 = N3.frac (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_e1cbcb251e4fcd12
  have hBridge2 : q11EdgeS001G014082F03AtanP5 = N3.frac (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_204fd5bd26bfe1c4
  have hBridge3 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (278317997 : Int) * (278317997 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (77460907454092009 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F03AtanDown ^ 2) = (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanDown) := pow_two q11EdgeS001G014082F03AtanDown
  have hBridge10 : (q11EdgeS001G014082F03AtanDown ^ 2) = N3.frac (77460907454092009) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2788771311811544002684810373944440546250325421644588321497395834613998405454048119049 : Int) * (77460907454092009 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F03AtanP5 * (q11EdgeS001G014082F03AtanDown ^ 2)) = N3.frac (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F03AtanP5 * (q11EdgeS001G014082F03AtanDown ^ 2)) = q11EdgeS001G014082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F03AtanDown ^ 2) 5 q11EdgeS001G014082F03AtanP5 q11EdgeS001G014082F03AtanP6 q11EdgeS001G014082F03AtanP5_exact hBridge19
def q11EdgeS001G014082F03AtanSeries : QI := ⟨((8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Rat) / (45045 * 2 ^ 442)), ((8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS001G014082F03AtanShifted : QI := ⟨((8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Rat) / (45045 * 2 ^ 442)), ((8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS001G014082F03AtanPositive : QI := ⟨((15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703 : Rat) / (859165191650390625 * 2 ^ 442)), ((15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS001G014082F03AtanValue : QI := ⟨((1709298032395 : Rat) / 1099511627776), ((1709298032397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_de6d0be398cf19f4 : q11EdgeS001G014082F03AtanSeries.lo = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d46ece7e490e5a53 : q11EdgeS001G014082F03AtanSeries.hi = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanSeries_exact : atser q11EdgeS001G014082F03AtanRatio = q11EdgeS001G014082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082F03AtanRatio q11EdgeS001G014082F03AtanDown q11EdgeS001G014082F03AtanUp q11EdgeS001G014082F03AtanH0 q11EdgeS001G014082F03AtanP6 q11EdgeS001G014082F03AtanSeries
    q11EdgeS001G014082F03AtanDown_exact q11EdgeS001G014082F03AtanUp_exact q11EdgeS001G014082F03AtanH0_exact q11EdgeS001G014082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03AtanDown = N3.frac (278317997) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G014082F03AtanUp = N3.frac (17812351809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F03AtanH0 = N3.frac (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_43efe2e01a3bc82e
  have hBridge7 : q11EdgeS001G014082F03AtanP6 = N3.frac (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_e1cbcb251e4fcd12
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (278317997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278317997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (278317997 : Int) * (7760036711059125182924809538771601306081845113184942588980323061364573768710801605117165978549596734464493 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (2159757874068443469483891592437405915991283049965871511924997786851896258066331575000594585466468728293898559380521 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanH0) = N3.frac (2159757874068443469483891592437405915991283049965871511924997786851896258066331575000594585466468728293898559380521) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (278317997 : Int) * (216020756494860779140445292259792468808597918233614930643159074373912674191126589578604785004631579441 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) = N3.frac (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) / (13 : Rat)) = N3.frac (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2159757874068443469483891592437405915991283049965871511924997786851896258066331575000594585466468728293898559380521 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanH0) - ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) / (13 : Rat))) = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2159757874068443469483891592437405915991283049965871511924997786851896258066331575000594585466468728293898559380521 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (60122464258074392844228115429825043554493948981149485565897955332121404533787947584958357817104696912965499677 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (8286824158936876728604524933649061991066748394197843029114844802760100339140144565045846483660607552176953840386211378238118581426543493 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanH0) + ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) / (13 : Rat))) = N3.frac (8286824158936876728604524933649061991066748394197843029114844802760100339140144565045846483660607552176953840386211378238118581426543493) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17812351809 : Int) * 17179869184 - (278317997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS001G014082F03AtanUp - q11EdgeS001G014082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8286824158936876728604524933649061991066748394197843029114844802760100339140144565045846483660607552176953840386211378238118581426543493 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanH0) + ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F03AtanUp - q11EdgeS001G014082F03AtanDown)) = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082F03AtanSeries.lo = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_de6d0be398cf19f4
  have hBridge52 : q11EdgeS001G014082F03AtanSeries.hi = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d46ece7e490e5a53
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanH0) - ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) / (13 : Rat))) = q11EdgeS001G014082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanH0) + ((q11EdgeS001G014082F03AtanDown * q11EdgeS001G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F03AtanUp - q11EdgeS001G014082F03AtanDown)) = q11EdgeS001G014082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_695d883fbc7e5c98 : q11EdgeS001G014082F03AtanShifted.lo = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82d1c1ee01849853 : q11EdgeS001G014082F03AtanShifted.hi = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanShifted_exact : atanS q11EdgeS001G014082F03AtanReduced = q11EdgeS001G014082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082F03AtanReduced q11EdgeS001G014082F03AtanRatio q11EdgeS001G014082F03AtanIndex q11EdgeS001G014082F03AtanSeries q11EdgeS001G014082F03AtanShifted
    q11EdgeS001G014082F03AtanIndex_exact q11EdgeS001G014082F03AtanRatio_exact q11EdgeS001G014082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03AtanSeries.lo = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_de6d0be398cf19f4
  have hBridge5 : q11EdgeS001G014082F03AtanSeries.hi = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d46ece7e490e5a53
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082F03AtanSeries.lo) = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082F03AtanSeries.hi) = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082F03AtanShifted.lo = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_695d883fbc7e5c98
  have hBridge17 : q11EdgeS001G014082F03AtanShifted.hi = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_82d1c1ee01849853
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082F03AtanSeries.lo) = q11EdgeS001G014082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082F03AtanSeries.hi) = q11EdgeS001G014082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3957e2aacecb2dcd : q11EdgeS001G014082F03AtanPositive.lo = N3.frac (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ce1ddb1bf609c3d : q11EdgeS001G014082F03AtanPositive.hi = N3.frac (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F03AtanPositive_exact : atanP q11EdgeS001G014082F03AtanMagnitude = q11EdgeS001G014082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082F03AtanMagnitude q11EdgeS001G014082F03AtanReduced q11EdgeS001G014082F03AtanShifted q11EdgeS001G014082F03AtanPositive
    q11EdgeS001G014082F03AtanReduced_exact q11EdgeS001G014082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03AtanMagnitude = N3.frac (24634416679165308487) (399083452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt7 : (1 : Int) * 399083452500000000 < (24634416679165308487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24235333226665308486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082F03AtanShifted.lo = N3.frac (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_695d883fbc7e5c98
  have hBridge24 : q11EdgeS001G014082F03AtanShifted.hi = N3.frac (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_82d1c1ee01849853
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (8286824159402146511638224123333265507478251073714569418866814295301928542001638453580840930108977051930969074854332411764168224783031173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F03AtanShifted.hi) = N3.frac (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (8286824158936876728604108284971753535524337893357914341563012159693660973205172892215394882327188401700190078966538842688511730513781883 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F03AtanShifted.lo) = N3.frac (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082F03AtanPositive.lo = N3.frac (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3957e2aacecb2dcd
  have hBridge46 : q11EdgeS001G014082F03AtanPositive.hi = N3.frac (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9ce1ddb1bf609c3d
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F03AtanShifted.hi) = q11EdgeS001G014082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F03AtanShifted.lo) = q11EdgeS001G014082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082F03AtanValue_exact : atanI q11EdgeS001G014082F03AtanArgument = q11EdgeS001G014082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082F03AtanArgument q11EdgeS001G014082F03AtanMagnitude q11EdgeS001G014082F03AtanPositive q11EdgeS001G014082F03AtanValue
    q11EdgeS001G014082F03AtanMagnitude_exact q11EdgeS001G014082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03AtanArgument = N3.frac (24634416679165308487) (399083452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt7 : (0 : Int) * 399083452500000000 ≤ (24634416679165308487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24634416679165308487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F03AtanPositive.lo = N3.frac (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3957e2aacecb2dcd
  have hBridge10 : q11EdgeS001G014082F03AtanPositive.hi = N3.frac (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9ce1ddb1bf609c3d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709298032395 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1111723516987761900317470298032504161506720087757808630768754821461080732038126273436347331112205698074514689586816930907135100880098473099884681494528 rfl
  have hInt13 : (15168852323005744743609805198848595454030555903199038212948779564762751718738982709181756440273766576627156938140331779675659114068043325142891352218703 : Int) * 1099511627776 < ((1709298032395 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8645691043299121330128597430461652512031897729453414621462046171412795581251280460144562600369119871878374927425403685736313409993501526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS001G014082F03AtanPositive.lo) = N3.frac (1709298032395) 1099511627776 := root129_rdn_cert (1709298032395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709298032397 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1111723570638453486717989450856243081756066464458913452484789847335800982830762247290800406803073656773790184141671089140913019677621221083260540420095 rfl
  have hInt17 : (15168852323014619060504183165173465691181052713329634894244783088869412303704292932891652060239371871598596548601872653761760394090307821971530958054321 : Int) * 1099511627776 ≤ (1709298032397 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8645690989648429743728078277637913591782551352752309799746011145538075330458644486290109524678251913179099432870549527502535491195978778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS001G014082F03AtanPositive.hi) = N3.frac (1709298032397) 1099511627776 := root129_rup_cert (1709298032397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082F03AtanValue.lo = N3.frac (1709298032395) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082F03AtanValue.hi = N3.frac (1709298032397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709298032395 : Int) * 1099511627776 = (1709298032395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082F03AtanPositive.lo) = q11EdgeS001G014082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709298032397 : Int) * 1099511627776 = (1709298032397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082F03AtanPositive.hi) = q11EdgeS001G014082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082F03 : EV := ⟨⟨((5195267396575 : Rat) / 1099511627776), ((2597633698291 : Rat) / 549755813888)⟩, ⟨((1952085629547 : Rat) / 1099511627776), ((488021407387 : Rat) / 274877906944)⟩, ⟨((1709298032395 : Rat) / 1099511627776), ((1709298032397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082F03AtU_exact : edge q11EdgeS001G014082F03U q11EdgeS001G014082Y = q11EdgeS001G014082F03 := by
  refine q11Edge082_exact q11EdgeS001G014082F03U q11EdgeS001G014082Y q11EdgeS001G014082F03LogArgument q11EdgeS001G014082F03AtanArgument q11EdgeS001G014082F03LogValue q11EdgeS001G014082F03AtanValue q11EdgeS001G014082F03
    q11EdgeS001G014082F03LogArgument_exact q11EdgeS001G014082F03AtanArgument_exact q11EdgeS001G014082F03LogValue_exact q11EdgeS001G014082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F03U = N3.frac (73903250037495925461) (12521866988326445000) := rfl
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
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (73903250037495925461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73903250037495925461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082F03LogValue.lo = N3.frac (1952085629547) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G014082F03LogValue.hi = N3.frac (488021407387) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952085629547 : Int) * (1099511627776 : Int) = (1952085629547 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) = N3.frac (1952085629547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (488021407387 : Int) * (274877906944 : Int) = (488021407387 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) = N3.frac (488021407387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082F03AtanValue.lo = N3.frac (1709298032395) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082F03AtanValue.hi = N3.frac (1709298032397) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952085629547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852574001771 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) - (1 : Rat)) = N3.frac (852574001771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73903250037495925461 : Int) * (852574001771 : Int) * (13767938355129368332017336320000 : Int) = (63007989628350706970391897991431 : Int) * 12521866988326445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) - (1 : Rat))) = N3.frac (63007989628350706970391897991431) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1709298032395 : Int) * (86049614719558552075108352 : Int) = (12790360502243502070078125 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.lo) = N3.frac (12790360502243502070078125) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((63007989628350706970391897991431 : Int) * 86049614719558552075108352 + (12790360502243502070078125 : Int) * 13767938355129368332017336320000) * (13767938355129368332017336320000 : Int) = (65054447308709667301604397991431 : Int) * 13767938355129368332017336320000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.lo)) = N3.frac (65054447308709667301604397991431) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((488021407387 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213143500443 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) - (1 : Rat)) = N3.frac (213143500443) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (73903250037495925461 : Int) * (213143500443 : Int) * (3441984588782342083004334080000 : Int) = (15751997407106152555107348479223 : Int) * 12521866988326445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) - (1 : Rat))) = N3.frac (15751997407106152555107348479223) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1709298032397 : Int) * (86049614719558552075108352 : Int) = (12790360502258467699546875 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.hi) = N3.frac (12790360502258467699546875) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15751997407106152555107348479223 : Int) * 86049614719558552075108352 + (12790360502258467699546875 : Int) * 3441984588782342083004334080000) * (3441984588782342083004334080000 : Int) = (16263611827196491263089223479223 : Int) * 3441984588782342083004334080000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.hi)) = N3.frac (16263611827196491263089223479223) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13767938355129368332017336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5195267396575 : Int) * 13767938355129368332017336320000 ≤ (65054447308709667301604397991431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9347465370496090986252605587456 rfl
  have hInt80 : (65054447308709667301604397991431 : Int) * 1099511627776 < ((5195267396575 : Int)+1) * 13767938355129368332017336320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4420472984633277345764730732543 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.lo))) = N3.frac (5195267396575) 1099511627776 := root129_rdn_cert (5195267396575 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3441984588782342083004334080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5195267396582 : Int)-1) * 3441984588782342083004334080000 < (16263611827196491263089223479223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657524841311051223145065218047 rfl
  have hInt84 : (16263611827196491263089223479223 : Int) * 1099511627776 ≤ (5195267396582 : Int) * 3441984588782342083004334080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784459747471290859859268861952 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.hi))) = N3.frac (5195267396582) 1099511627776 := root129_rup_cert (5195267396582 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082F03.g.lo = N3.frac (5195267396575) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5195267396575 : Int) * 1099511627776 = (5195267396575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.lo))) = q11EdgeS001G014082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082F03.g.hi = N3.frac (2597633698291) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5195267396582 : Int) * 549755813888 = (2597633698291 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F03AtanValue.hi))) = q11EdgeS001G014082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082F03.l.lo = N3.frac (1952085629547) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952085629547 : Int) * 1099511627776 = (1952085629547 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.lo) = q11EdgeS001G014082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082F03.l.hi = N3.frac (488021407387) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (488021407387 : Int) * 274877906944 = (488021407387 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F03LogValue.hi) = q11EdgeS001G014082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082F03.a.lo = N3.frac (1709298032395) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709298032395 : Int) * 1099511627776 = (1709298032395 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082F03AtanValue.lo = q11EdgeS001G014082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082F03.a.hi = N3.frac (1709298032397) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709298032397 : Int) * 1099511627776 = (1709298032397 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082F03AtanValue.hi = q11EdgeS001G014082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082F03_exact : edge (q11EdgeS001G014082X + frequencyEdge 3) q11EdgeS001G014082Y = q11EdgeS001G014082F03 := by
  rw [q11EdgeS001G014082F03U_exact]
  exact q11EdgeS001G014082F03AtU_exact

end Li2Lean.P0.Q11Data
end
