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
def q11EdgeS001G014082F01U : Rat := ((48859516060843035461 : Rat) / 12521866988326445000)
def q11EdgeS001G014082F01LogArgument : Rat := ((2388685718118312410698718716108503482521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082F01AtanArgument : Rat := ((48859516060843035461 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082F01U_exact : q11EdgeS001G014082X + frequencyEdge 1 = q11EdgeS001G014082F01U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 2 + (3 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (48859516060843035461 : Int) * 12521866988326445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G014082X + frequencyEdge 1) = N3.frac (48859516060843035461) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082F01U = N3.frac (48859516060843035461) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48859516060843035461 : Int) * 12521866988326445000 = (48859516060843035461 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X + frequencyEdge 1) = q11EdgeS001G014082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082F01LogArgument_exact : q11EdgeS001G014082F01U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082F01LogArgument := by
  have hBridge1 : q11EdgeS001G014082F01U = N3.frac (48859516060843035461) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48859516060843035461 : Int) * (48859516060843035461 : Int) * (156797152873339593881901886338025000000 : Int) = (2387252309699778532892468716108503482521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082F01U * q11EdgeS001G014082F01U) = N3.frac (2387252309699778532892468716108503482521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01U ^ 2) = (q11EdgeS001G014082F01U * q11EdgeS001G014082F01U) := pow_two q11EdgeS001G014082F01U
  have hBridge8 : (q11EdgeS001G014082F01U ^ 2) = N3.frac (2387252309699778532892468716108503482521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2387252309699778532892468716108503482521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (2388685718118312410698718716108503482521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082F01U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (2388685718118312410698718716108503482521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082F01LogArgument = N3.frac (2388685718118312410698718716108503482521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2388685718118312410698718716108503482521 : Int) * 156797152873339593881901886338025000000 = (2388685718118312410698718716108503482521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082F01U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082F01AtanArgument_exact : q11EdgeS001G014082F01U / q11EdgeS001G014082Y = q11EdgeS001G014082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G014082F01U = N3.frac (48859516060843035461) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48859516060843035461 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (48859516060843035461 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082F01U / q11EdgeS001G014082Y) = N3.frac (48859516060843035461) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082F01AtanArgument = N3.frac (48859516060843035461) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48859516060843035461 : Int) * 1197250357500000000 = (48859516060843035461 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082F01U / q11EdgeS001G014082Y) = q11EdgeS001G014082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082F01LogK : Int := 4
def q11EdgeS001G014082F01LogDown : Rat := ((1046889115189 : Rat) / 1099511627776)
def q11EdgeS001G014082F01LogUp : Rat := ((523444557595 : Rat) / 549755813888)
def q11EdgeS001G014082F01LogY : Rat := ((-52622512587 : Rat) / 2146400742965)
theorem q11EdgeS001G014082F01LogK_exact : logRed q11EdgeS001G014082F01LogArgument = q11EdgeS001G014082F01LogK := by
  have hBridge1 : q11EdgeS001G014082F01LogArgument = N3.frac (2388685718118312410698718716108503482521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-55453952690276631889806873218590980119 : Int) * 2388685718118312410698718716108503482521 + (844798916160645676384958694774638893767 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082F01LogArgument.num = (2388685718118312410698718716108503482521 : Int) ∧ q11EdgeS001G014082F01LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (-55453952690276631889806873218590980119) (844798916160645676384958694774638893767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2388685718118312410698718716108503482521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2388685718118312410698718716108503482521 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2388685718118312410698718716108503482521 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2508754445973433502110430181408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2388685718118312410698718716108503482521 : Int) * 1 * (2508754445973433502110430181408400000000 : Int) = (2388685718118312410698718716108503482521 : Int) * 156797152873339593881901886338025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082F01LogArgument / pow2z (4 : Int)) = N3.frac (2388685718118312410698718716108503482521) (2508754445973433502110430181408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2508754445973433502110430181408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508754445973433502110430181408399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2388685718118312410698718716108503482521 : Int) * 3 ≤ (4 : Int) * 2508754445973433502110430181408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2868960629538796776345564577308089552437 rfl
  have hBridge42 : (q11EdgeS001G014082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2508754445973433502110430181408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508754445973433502110430181408399999999 rfl
  have hInt45 : (2 : Int) * 2508754445973433502110430181408400000000 ≤ (2388685718118312410698718716108503482521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2148548262408070227875295785508710447563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 126 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G014082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2388685718118312410698718716108503482521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G014082F01LogDown_exact : rdn (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK) = q11EdgeS001G014082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogArgument = N3.frac (2388685718118312410698718716108503482521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2508754445973433502110430181408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2388685718118312410698718716108503482521 : Int) * 1 * (2508754445973433502110430181408400000000 : Int) = (2388685718118312410698718716108503482521 : Int) * 156797152873339593881901886338025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK) = N3.frac (2388685718118312410698718716108503482521) (2508754445973433502110430181408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2508754445973433502110430181408400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046889115189 : Int) * 2508754445973433502110430181408400000000 ≤ (2388685718118312410698718716108503482521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1951471616733036283216862449841874103296 rfl
  have hInt18 : (2388685718118312410698718716108503482521 : Int) * 1099511627776 < ((1046889115189 : Int)+1) * 2508754445973433502110430181408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557282829240397218893567731566525896703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK)) = N3.frac (1046889115189) 1099511627776 := root129_rdn_cert (1046889115189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F01LogDown = N3.frac (1046889115189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046889115189 : Int) * 1099511627776 = (1046889115189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK)) = q11EdgeS001G014082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F01LogUp_exact : rup (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK) = q11EdgeS001G014082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogArgument = N3.frac (2388685718118312410698718716108503482521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2508754445973433502110430181408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2388685718118312410698718716108503482521 : Int) * 1 * (2508754445973433502110430181408400000000 : Int) = (2388685718118312410698718716108503482521 : Int) * 156797152873339593881901886338025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK) = N3.frac (2388685718118312410698718716108503482521) (2508754445973433502110430181408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2508754445973433502110430181408400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046889115190 : Int)-1) * 2508754445973433502110430181408400000000 < (2388685718118312410698718716108503482521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951471616733036283216862449841874103295 rfl
  have hInt18 : (2388685718118312410698718716108503482521 : Int) * 1099511627776 ≤ (1046889115190 : Int) * 2508754445973433502110430181408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557282829240397218893567731566525896704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK)) = N3.frac (1046889115190) 1099511627776 := root129_rup_cert (1046889115190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F01LogUp = N3.frac (523444557595) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046889115190 : Int) * 549755813888 = (523444557595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082F01LogArgument / pow2z q11EdgeS001G014082F01LogK)) = q11EdgeS001G014082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F01LogY_exact : logCoordinate q11EdgeS001G014082F01LogDown = q11EdgeS001G014082F01LogY := by
  have hBridge1 : q11EdgeS001G014082F01LogDown = N3.frac (1046889115189) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046889115189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-52622512587 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082F01LogDown - (1 : Rat)) = N3.frac (-52622512587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046889115189 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2146400742965 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082F01LogDown + (1 : Rat)) = N3.frac (2146400742965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52622512587 : Int) * 1099511627776 * (2146400742965 : Int) = (-52622512587 : Int) * 1099511627776 * (2146400742965 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082F01LogDown - (1 : Rat)) / (q11EdgeS001G014082F01LogDown + (1 : Rat))) = N3.frac (-52622512587) (2146400742965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082F01LogDown = ((q11EdgeS001G014082F01LogDown - (1 : Rat)) / (q11EdgeS001G014082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082F01LogDown = N3.frac (-52622512587) (2146400742965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt23 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52622512587 : Int) * 2146400742965 = (-52622512587 : Int) * 2146400742965 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082F01LogDown = q11EdgeS001G014082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082F01LogH0 : Rat := ((159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868 : Rat) / 159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125)
def q11EdgeS001G014082F01LogH1 : Rat := ((34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141 : Rat) / 104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375)
def q11EdgeS001G014082F01LogH2 : Rat := ((1506510228149203334846287562859411503918292546856297031323703943271749227488 : Rat) / 7529317050208485055366292173044804064915491451937833598048078001539477703125)
def q11EdgeS001G014082F01LogH3 : Rat := ((233581803877282665371873909147457354152711005467527 : Rat) / 1634308220305134666564216969238814111346659979048125)
def q11EdgeS001G014082F01LogH4 : Rat := ((50702319802886464727796596 : Rat) / 456096578790669695702131275)
def q11EdgeS001G014082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F01LogP1 : Rat := ((2769128830968973432569 : Rat) / 4607036149400703996991225)
def q11EdgeS001G014082F01LogP2 : Rat := ((7668074482503593436200667241564550389939761 : Rat) / 21224782081884865799535285314789793653852727000625)
def q11EdgeS001G014082F01LogP3 : Rat := ((21233886127518191615288298588605549033716889249736727661305476009 : Rat) / 97783338314395909809951846403179273570331057817374462312312701318694515625)
def q11EdgeS001G014082F01LogP4 : Rat := ((58799366269222752279119669361813312709184996917724537769645681134919938198117208737121 : Rat) / 450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625)
def q11EdgeS001G014082F01LogP5 : Rat := ((162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849 : Rat) / 2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625)
def q11EdgeS001G014082F01LogP6 : Rat := ((450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081 : Rat) / 9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625)
theorem q11EdgeS001G014082F01LogH6_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 6 0 = q11EdgeS001G014082F01LogH6 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082F01LogH5_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 5 1 = q11EdgeS001G014082F01LogH5 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2769128830968973432569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4607036149400703996991225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH6)) = q11EdgeS001G014082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 5 0 q11EdgeS001G014082F01LogH6 q11EdgeS001G014082F01LogH5 q11EdgeS001G014082F01LogH6_exact hBridge32
theorem q11EdgeS001G014082F01LogH4_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 4 2 = q11EdgeS001G014082F01LogH4 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH4 = N3.frac (50702319802886464727796596) (456096578790669695702131275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50677397643407743966903475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2769128830968973432569 : Int) * (1 : Int) * (50677397643407743966903475 : Int) = (2769128830968973432569 : Int) * 4607036149400703996991225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH5) = N3.frac (2769128830968973432569) (50677397643407743966903475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50677397643407743966903475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456096578790669695702131275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50677397643407743966903475 + (2769128830968973432569 : Int) * 9) * (456096578790669695702131275 : Int) = (50702319802886464727796596 : Int) * 9 * 50677397643407743966903475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH5)) = N3.frac (50702319802886464727796596) (456096578790669695702131275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456096578790669695702131275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456096578790669695702131275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50702319802886464727796596 : Int) * 456096578790669695702131275 = (50702319802886464727796596 : Int) * 456096578790669695702131275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH5)) = q11EdgeS001G014082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 4 1 q11EdgeS001G014082F01LogH5 q11EdgeS001G014082F01LogH4 q11EdgeS001G014082F01LogH5_exact hBridge32
theorem q11EdgeS001G014082F01LogH3_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 3 3 = q11EdgeS001G014082F01LogH3 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH3 = N3.frac (233581803877282665371873909147457354152711005467527) (1634308220305134666564216969238814111346659979048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F01LogH4 = N3.frac (50702319802886464727796596) (456096578790669695702131275) := rfl
  have hInt19 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456096578790669695702131275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233472602900733523794888138462687730192379997006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2769128830968973432569 : Int) * (50702319802886464727796596 : Int) * (233472602900733523794888138462687730192379997006875 : Int) = (15600139507020225283681526395660565761572637236 : Int) * 4607036149400703996991225 * 456096578790669695702131275 := rfl
  have hBridge23 : ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH4) = N3.frac (15600139507020225283681526395660565761572637236) (233472602900733523794888138462687730192379997006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233472602900733523794888138462687730192379997006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1634308220305134666564216969238814111346659979048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233472602900733523794888138462687730192379997006875 + (15600139507020225283681526395660565761572637236 : Int) * 7) * (1634308220305134666564216969238814111346659979048125 : Int) = (233581803877282665371873909147457354152711005467527 : Int) * 7 * 233472602900733523794888138462687730192379997006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH4)) = N3.frac (233581803877282665371873909147457354152711005467527) (1634308220305134666564216969238814111346659979048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1634308220305134666564216969238814111346659979048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1634308220305134666564216969238814111346659979048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233581803877282665371873909147457354152711005467527 : Int) * 1634308220305134666564216969238814111346659979048125 = (233581803877282665371873909147457354152711005467527 : Int) * 1634308220305134666564216969238814111346659979048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH4)) = q11EdgeS001G014082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 3 2 q11EdgeS001G014082F01LogH4 q11EdgeS001G014082F01LogH3 q11EdgeS001G014082F01LogH4_exact hBridge32
theorem q11EdgeS001G014082F01LogH2_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 2 4 = q11EdgeS001G014082F01LogH2 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH2 = N3.frac (1506510228149203334846287562859411503918292546856297031323703943271749227488) (7529317050208485055366292173044804064915491451937833598048078001539477703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F01LogH3 = N3.frac (233581803877282665371873909147457354152711005467527) (1634308220305134666564216969238814111346659979048125) := rfl
  have hInt19 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1634308220305134666564216969238814111346659979048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2769128830968973432569 : Int) * (233581803877282665371873909147457354152711005467527 : Int) * (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) = (646818107506323773029128250450690935194256468730311714088342963853686863 : Int) * 4607036149400703996991225 * 1634308220305134666564216969238814111346659979048125 := rfl
  have hBridge23 : ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH3) = N3.frac (646818107506323773029128250450690935194256468730311714088342963853686863) (7529317050208485055366292173044804064915491451937833598048078001539477703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7529317050208485055366292173044804064915491451937833598048078001539477703125 + (646818107506323773029128250450690935194256468730311714088342963853686863 : Int) * 5) * (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) = (1506510228149203334846287562859411503918292546856297031323703943271749227488 : Int) * 5 * 7529317050208485055366292173044804064915491451937833598048078001539477703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH3)) = N3.frac (1506510228149203334846287562859411503918292546856297031323703943271749227488) (7529317050208485055366292173044804064915491451937833598048078001539477703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1506510228149203334846287562859411503918292546856297031323703943271749227488 : Int) * 7529317050208485055366292173044804064915491451937833598048078001539477703125 = (1506510228149203334846287562859411503918292546856297031323703943271749227488 : Int) * 7529317050208485055366292173044804064915491451937833598048078001539477703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH3)) = q11EdgeS001G014082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 2 3 q11EdgeS001G014082F01LogH3 q11EdgeS001G014082F01LogH2 q11EdgeS001G014082F01LogH3_exact hBridge32
theorem q11EdgeS001G014082F01LogH1_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 1 5 = q11EdgeS001G014082F01LogH1 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH1 = N3.frac (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141) (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F01LogH2 = N3.frac (1506510228149203334846287562859411503918292546856297031323703943271749227488) (7529317050208485055366292173044804064915491451937833598048078001539477703125) := rfl
  have hInt19 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7529317050208485055366292173044804064915491451937833598048078001539477703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34687835830609566073231494365197635840135841184253112223295421073832053192438134250096057973780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2769128830968973432569 : Int) * (1506510228149203334846287562859411503918292546856297031323703943271749227488 : Int) * (34687835830609566073231494365197635840135841184253112223295421073832053192438134250096057973780078125 : Int) = (4171720906917604883025039392033182782104139177592892498918757056112859234054396980364021409256672 : Int) * 4607036149400703996991225 * 7529317050208485055366292173044804064915491451937833598048078001539477703125 := rfl
  have hBridge23 : ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH2) = N3.frac (4171720906917604883025039392033182782104139177592892498918757056112859234054396980364021409256672) (34687835830609566073231494365197635840135841184253112223295421073832053192438134250096057973780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34687835830609566073231494365197635840135841184253112223295421073832053192438134250096057973780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34687835830609566073231494365197635840135841184253112223295421073832053192438134250096057973780078125 + (4171720906917604883025039392033182782104139177592892498918757056112859234054396980364021409256672 : Int) * 3) * (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 : Int) = (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141 : Int) * 3 * 34687835830609566073231494365197635840135841184253112223295421073832053192438134250096057973780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH2)) = N3.frac (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141) (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141 : Int) * 104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 = (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141 : Int) * 104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH2)) = q11EdgeS001G014082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 1 4 q11EdgeS001G014082F01LogH2 q11EdgeS001G014082F01LogH1 q11EdgeS001G014082F01LogH2_exact hBridge32
theorem q11EdgeS001G014082F01LogH0_exact : hsum (q11EdgeS001G014082F01LogY ^ 2) 0 6 = q11EdgeS001G014082F01LogH0 := by
  have hBridge1 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt2 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge6 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge8 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F01LogH0 = N3.frac (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868) (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F01LogH1 = N3.frac (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141) (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375) := rfl
  have hInt19 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2769128830968973432569 : Int) * (34700350993330318887880569483373735388482153601785890900792177345000391770140297441037150038007848141 : Int) * (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) = (32029914126791280652960003490292475464886780277756903687646089853082593578426219117637939773811847403094179485915351834743 : Int) * 4607036149400703996991225 * 104063507491828698219694483095592907520407523552759336669886263221496159577314402750288173921340234375 := rfl
  have hBridge23 : ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH1) = N3.frac (32029914126791280652960003490292475464886780277756903687646089853082593578426219117637939773811847403094179485915351834743) (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 + (32029914126791280652960003490292475464886780277756903687646089853082593578426219117637939773811847403094179485915351834743 : Int) * 1) * (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) = (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868 : Int) * 1 * 159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH1)) = N3.frac (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868) (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868 : Int) * 159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 = (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868 : Int) * 159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F01LogY ^ 2) * q11EdgeS001G014082F01LogH1)) = q11EdgeS001G014082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 0 5 q11EdgeS001G014082F01LogH1 q11EdgeS001G014082F01LogH0 q11EdgeS001G014082F01LogH1_exact hBridge32
theorem q11EdgeS001G014082F01LogP0_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F01LogP0 := by
  have hBridge1 : q11EdgeS001G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082F01LogP1_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F01LogP1 := by
  have hBridge1 : q11EdgeS001G014082F01LogP1 = N3.frac (2769128830968973432569) (4607036149400703996991225) := rfl
  have hBridge2 : q11EdgeS001G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt4 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge8 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge10 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2769128830968973432569 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 1 * 4607036149400703996991225 := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogP0 * (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2769128830968973432569 : Int) * 4607036149400703996991225 = (2769128830968973432569 : Int) * 4607036149400703996991225 := rfl
  have hBridge19 : (q11EdgeS001G014082F01LogP0 * (q11EdgeS001G014082F01LogY ^ 2)) = q11EdgeS001G014082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 0 q11EdgeS001G014082F01LogP0 q11EdgeS001G014082F01LogP1 q11EdgeS001G014082F01LogP0_exact hBridge19
theorem q11EdgeS001G014082F01LogP2_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F01LogP2 := by
  have hBridge1 : q11EdgeS001G014082F01LogP2 = N3.frac (7668074482503593436200667241564550389939761) (21224782081884865799535285314789793653852727000625) := rfl
  have hBridge2 : q11EdgeS001G014082F01LogP1 = N3.frac (2769128830968973432569) (4607036149400703996991225) := rfl
  have hBridge3 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt4 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge8 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge10 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge9.trans hBridge8
  have hInt11 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21224782081884865799535285314789793653852727000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2769128830968973432569 : Int) * (2769128830968973432569 : Int) * (21224782081884865799535285314789793653852727000625 : Int) = (7668074482503593436200667241564550389939761 : Int) * 4607036149400703996991225 * 4607036149400703996991225 := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogP1 * (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (7668074482503593436200667241564550389939761) (21224782081884865799535285314789793653852727000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21224782081884865799535285314789793653852727000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21224782081884865799535285314789793653852727000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7668074482503593436200667241564550389939761 : Int) * 21224782081884865799535285314789793653852727000625 = (7668074482503593436200667241564550389939761 : Int) * 21224782081884865799535285314789793653852727000625 := rfl
  have hBridge19 : (q11EdgeS001G014082F01LogP1 * (q11EdgeS001G014082F01LogY ^ 2)) = q11EdgeS001G014082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 1 q11EdgeS001G014082F01LogP1 q11EdgeS001G014082F01LogP2 q11EdgeS001G014082F01LogP1_exact hBridge19
theorem q11EdgeS001G014082F01LogP3_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F01LogP3 := by
  have hBridge1 : q11EdgeS001G014082F01LogP3 = N3.frac (21233886127518191615288298588605549033716889249736727661305476009) (97783338314395909809951846403179273570331057817374462312312701318694515625) := rfl
  have hBridge2 : q11EdgeS001G014082F01LogP2 = N3.frac (7668074482503593436200667241564550389939761) (21224782081884865799535285314789793653852727000625) := rfl
  have hBridge3 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt4 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge8 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge10 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge9.trans hBridge8
  have hInt11 : (21224782081884865799535285314789793653852727000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97783338314395909809951846403179273570331057817374462312312701318694515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7668074482503593436200667241564550389939761 : Int) * (2769128830968973432569 : Int) * (97783338314395909809951846403179273570331057817374462312312701318694515625 : Int) = (21233886127518191615288298588605549033716889249736727661305476009 : Int) * 21224782081884865799535285314789793653852727000625 * 4607036149400703996991225 := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogP2 * (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (21233886127518191615288298588605549033716889249736727661305476009) (97783338314395909809951846403179273570331057817374462312312701318694515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97783338314395909809951846403179273570331057817374462312312701318694515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97783338314395909809951846403179273570331057817374462312312701318694515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21233886127518191615288298588605549033716889249736727661305476009 : Int) * 97783338314395909809951846403179273570331057817374462312312701318694515625 = (21233886127518191615288298588605549033716889249736727661305476009 : Int) * 97783338314395909809951846403179273570331057817374462312312701318694515625 := rfl
  have hBridge19 : (q11EdgeS001G014082F01LogP2 * (q11EdgeS001G014082F01LogY ^ 2)) = q11EdgeS001G014082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 2 q11EdgeS001G014082F01LogP2 q11EdgeS001G014082F01LogP3 q11EdgeS001G014082F01LogP2_exact hBridge19
theorem q11EdgeS001G014082F01LogP4_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F01LogP4 := by
  have hBridge1 : q11EdgeS001G014082F01LogP4 = N3.frac (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121) (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625) := rfl
  have hBridge2 : q11EdgeS001G014082F01LogP3 = N3.frac (21233886127518191615288298588605549033716889249736727661305476009) (97783338314395909809951846403179273570331057817374462312312701318694515625) := rfl
  have hBridge3 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt4 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge8 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge10 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge9.trans hBridge8
  have hInt11 : (97783338314395909809951846403179273570331057817374462312312701318694515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21233886127518191615288298588605549033716889249736727661305476009 : Int) * (2769128830968973432569 : Int) * (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 : Int) = (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121 : Int) * 97783338314395909809951846403179273570331057817374462312312701318694515625 * 4607036149400703996991225 := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogP3 * (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121) (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121 : Int) * 450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 = (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121 : Int) * 450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 := rfl
  have hBridge19 : (q11EdgeS001G014082F01LogP3 * (q11EdgeS001G014082F01LogY ^ 2)) = q11EdgeS001G014082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 3 q11EdgeS001G014082F01LogP3 q11EdgeS001G014082F01LogP4 q11EdgeS001G014082F01LogP3_exact hBridge19
theorem q11EdgeS001G014082F01LogP5_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F01LogP5 := by
  have hBridge1 : q11EdgeS001G014082F01LogP5 = N3.frac (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849) (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625) := rfl
  have hBridge2 : q11EdgeS001G014082F01LogP4 = N3.frac (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121) (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625) := rfl
  have hBridge3 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt4 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge8 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge10 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge9.trans hBridge8
  have hInt11 : (450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58799366269222752279119669361813312709184996917724537769645681134919938198117208737121 : Int) * (2769128830968973432569 : Int) * (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 : Int) = (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849 : Int) * 450491374423500858093915511236332932988777158237053405497343130828987703797897847403844908750390625 * 4607036149400703996991225 := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogP4 * (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849) (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849 : Int) * 2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 = (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849 : Int) * 2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 := rfl
  have hBridge19 : (q11EdgeS001G014082F01LogP4 * (q11EdgeS001G014082F01LogY ^ 2)) = q11EdgeS001G014082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 4 q11EdgeS001G014082F01LogP4 q11EdgeS001G014082F01LogP5 q11EdgeS001G014082F01LogP4_exact hBridge19
theorem q11EdgeS001G014082F01LogP6_exact : (q11EdgeS001G014082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F01LogP6 := by
  have hBridge1 : q11EdgeS001G014082F01LogP6 = N3.frac (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081) (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625) := rfl
  have hBridge2 : q11EdgeS001G014082F01LogP5 = N3.frac (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849) (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625) := rfl
  have hBridge3 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hInt4 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge8 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge10 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge9.trans hBridge8
  have hInt11 : (2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162823020378809288794829129105437099307850167994312134854152984755146383670434034559916624821427212940693849 : Int) * (2769128830968973432569 : Int) * (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 : Int) = (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081 : Int) * 2075430046962276182712755299978197031181413888563835492330727380707699710243850083601444676754246201739116184674543447265625 * 4607036149400703996991225 := rfl
  have hBridge15 : (q11EdgeS001G014082F01LogP5 * (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081) (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081 : Int) * 9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 = (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081 : Int) * 9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 := rfl
  have hBridge19 : (q11EdgeS001G014082F01LogP5 * (q11EdgeS001G014082F01LogY ^ 2)) = q11EdgeS001G014082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01LogY ^ 2) 5 q11EdgeS001G014082F01LogP5 q11EdgeS001G014082F01LogP6 q11EdgeS001G014082F01LogP5_exact hBridge19
def q11EdgeS001G014082F01LogPositive : QI := ⟨((2994570094325 : Rat) / 1099511627776), ((2994570094327 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082F01LogPositive_exact : logPos q11EdgeS001G014082F01LogArgument q11EdgeS001G014082F01LogK = q11EdgeS001G014082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082F01LogArgument q11EdgeS001G014082F01LogK q11EdgeS001G014082F01LogDown q11EdgeS001G014082F01LogUp q11EdgeS001G014082F01LogY q11EdgeS001G014082F01LogH0 q11EdgeS001G014082F01LogP6 q11EdgeS001G014082F01LogPositive
    q11EdgeS001G014082F01LogDown_exact q11EdgeS001G014082F01LogUp_exact q11EdgeS001G014082F01LogY_exact q11EdgeS001G014082F01LogH0_exact q11EdgeS001G014082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01LogDown = N3.frac (1046889115189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082F01LogUp = N3.frac (523444557595) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082F01LogY = N3.frac (-52622512587) (2146400742965) := rfl
  have hBridge7 : q11EdgeS001G014082F01LogH0 = N3.frac (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868) (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125) := rfl
  have hBridge8 : q11EdgeS001G014082F01LogP6 = N3.frac (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081) (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046889115189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046889115188 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2146400742965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146400742964 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52622512587 : Int) * 1 < (0 : Int) * 2146400742965 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52622512586 rfl
  have hBridge16 : q11EdgeS001G014082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082F01LogY) = N3.frac (52622512587) (2146400742965) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52622512587) (2146400742965))
  have hInt18 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52622512587 : Int) * (159840143530222057349535118101811463876433756199693089813153654404345960282354882656428878049850769381315040399425760791287868 : Int) * (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) = (-8411189964826996827780947610911105305338531148290038904229599657057743282460821886588836631648560125239884916031195604811596913770394516 : Int) * 2146400742965 * 159808113616095266068882158098321171400968869419415332909466008314492877688776456437311240110076957533911946219939845439453125 := rfl
  have hBridge22 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0) = N3.frac (-8411189964826996827780947610911105305338531148290038904229599657057743282460821886588836631648560125239884916031195604811596913770394516) (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8411189964826996827780947610911105305338531148290038904229599657057743282460821886588836631648560125239884916031195604811596913770394516 : Int) * (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) = (-16822379929653993655561895221822210610677062296580077808459199314115486564921643773177673263297120250479769832062391209623193827540789032 : Int) * 1 * 343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) = N3.frac (-16822379929653993655561895221822210610677062296580077808459199314115486564921643773177673263297120250479769832062391209623193827540789032) (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20522985103014702763874842043482197000133740704198692840377920620843831929305366729649976792558008302157102832543521367588478559621222096152463818409903564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52622512587 : Int) * (450877920076409503631264371562205191852065195950839119972874806693665383715291023086289003894913684352291690654297685490074568081 : Int) * (20522985103014702763874842043482197000133740704198692840377920620843831929305366729649976792558008302157102832543521367588478559621222096152463818409903564453125 : Int) = (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * 2146400742965 * 9561581251907607128372862426359702012578147097034865305567097870939695418651956769893270242640925493124251692826995157650028539027100539453369140625 := rfl
  have hBridge32 : ((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) = N3.frac (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547) (20522985103014702763874842043482197000133740704198692840377920620843831929305366729649976792558008302157102832543521367588478559621222096152463818409903564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2146400742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52622512587 : Int) * (-52622512587 : Int) * (4607036149400703996991225 : Int) = (2769128830968973432569 : Int) * 2146400742965 * 2146400742965 := rfl
  have hBridge37 : (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) = N3.frac (2769128830968973432569) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082F01LogY ^ 2) = (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogY) := pow_two q11EdgeS001G014082F01LogY
  have hBridge39 : (q11EdgeS001G014082F01LogY ^ 2) = N3.frac (2769128830968973432569) (4607036149400703996991225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4607036149400703996991225 - (2769128830968973432569 : Int) * 1) * (4607036149400703996991225 : Int) = (4604267020569735023558656 : Int) * 1 * 4607036149400703996991225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2)) = N3.frac (4604267020569735023558656) (4607036149400703996991225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20522985103014702763874842043482197000133740704198692840377920620843831929305366729649976792558008302157102832543521367588478559621222096152463818409903564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4607036149400703996991225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20510649452087870451748504764434161955218133272929437946193788199646984960823745352598630687565196493603593928674795892916229732886332393105108919910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4604267020569735023558656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * 4607036149400703996991225 * (20510649452087870451748504764434161955218133272929437946193788199646984960823745352598630687565196493603593928674795892916229732886332393105108919910400000000000 : Int) = (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * 20522985103014702763874842043482197000133740704198692840377920620843831929305366729649976792558008302157102832543521367588478559621222096152463818409903564453125 * (4604267020569735023558656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))) = N3.frac (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547) (20510649452087870451748504764434161955218133272929437946193788199646984960823745352598630687565196493603593928674795892916229732886332393105108919910400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20510649452087870451748504764434161955218133272929437946193788199646984960823745352598630687565196493603593928674795892916229732886332393105108919910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * (10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 : Int) = (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * 1 * 20510649452087870451748504764434161955218133272929437946193788199646984960823745352598630687565196493603593928674795892916229732886332393105108919910400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2)))) = N3.frac (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547) (10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G014082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G014082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523444557595 : Int) * 1099511627776 - (1046889115189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G014082F01LogUp - q11EdgeS001G014082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046889115189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046889115189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046889115189 : Int) = (1 : Int) * 1099511627776 * (1046889115189 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082F01LogUp - q11EdgeS001G014082F01LogDown) / q11EdgeS001G014082F01LogDown) = N3.frac (1) (1046889115189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (157932000781076602478463486686143047055179626201556672185692169137281784198342839215009456294252013000747673250795928375454968943224759426909338683310080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16822379929653993655561895221822210610677062296580077808459199314115486564921643773177673263297120250479769832062391209623193827540789032 : Int) * 10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 - (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * 343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625) * (157932000781076602478463486686143047055179626201556672185692169137281784198342839215009456294252013000747673250795928375454968943224759426909338683310080000000000 : Int) = (-7745472911760010202878080834766665137242131647014190535105911257833470529176719629630578674744627086351341751824246712229925707856163671901933718175459045753523 : Int) * 343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 * 10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) = N3.frac (-7745472911760010202878080834766665137242131647014190535105911257833470529176719629630578674744627086351341751824246712229925707856163671901933718175459045753523) (157932000781076602478463486686143047055179626201556672185692169137281784198342839215009456294252013000747673250795928375454968943224759426909338683310080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (157932000781076602478463486686143047055179626201556672185692169137281784198342839215009456294252013000747673250795928375454968943224759426909338683310080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7745472911760010202878080834766665137242131647014190535105911257833470529176719629630578674744627086351341751824246712229925707856163671901933718175459045753523 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 157932000781076602478463486686143047055179626201556672185692169137281784198342839215009456294252013000747673250795928375454968943224759426909338683310080000000000) * (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 : Int) = (21002686100323110325276226596476226169883507389247132376536237653361283843368137963071967976152856961810475348764322535474775755612828890240088714362024902572056517452153 : Int) * 157932000781076602478463486686143047055179626201556672185692169137281784198342839215009456294252013000747673250795928375454968943224759426909338683310080000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogK : Rat) * L2.lo)) = N3.frac (21002686100323110325276226596476226169883507389247132376536237653361283843368137963071967976152856961810475348764322535474775755612828890240088714362024902572056517452153) (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16822379929653993655561895221822210610677062296580077808459199314115486564921643773177673263297120250479769832062391209623193827540789032 : Int) * 10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 + (23726329024421239106602631599256787561712050615867653023984607613812598507724086686726350694579787380107014433751290220346416222411010935547 : Int) * 343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625) * (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 : Int) = (-38727364558800051010736549504072454863793852968785407391025900494323734080189968575625753203533626082000850752155946304613148316483119665576320492625999544693377 : Int) * 343012253797422011872468019009269153814228691242669138752790655327640380048390658138844802719214690034115355549368007548849454423291015625 * 10255324726043935225874252382217080977609066636464718973096894099823492480411872676299315343782598246801796964337397946458114866443166196552554459955200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) = N3.frac (-38727364558800051010736549504072454863793852968785407391025900494323734080189968575625753203533626082000850752155946304613148316483119665576320492625999544693377) (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046889115189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38727364558800051010736549504072454863793852968785407391025900494323734080189968575625753203533626082000850752155946304613148316483119665576320492625999544693377 : Int) * 1046889115189 + (1 : Int) * 789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000) * (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 : Int) = (-38727364558045759087696713676819834645195085692500629976189601972369572368386257293881446631174839698692768082332303385508663091066933026638476036792399544693377 : Int) * 789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 * 1046889115189 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogUp - q11EdgeS001G014082F01LogDown) / q11EdgeS001G014082F01LogDown)) = N3.frac (-38727364558045759087696713676819834645195085692500629976189601972369572368386257293881446631174839698692768082332303385508663091066933026638476036792399544693377) (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38727364558045759087696713676819834645195085692500629976189601972369572368386257293881446631174839698692768082332303385508663091066933026638476036792399544693377 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000) * (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 : Int) = (21002686100330476457403690761638677567252499989601557998024944165478753703926840934136587921724293998112859428868560528010478088749838693954740002769733797812412228132487 : Int) * 789660003905383012392317433430715235275898131007783360928460845686408920991714196075047281471260065003738366253979641877274844716123797134546693416550400000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogUp - q11EdgeS001G014082F01LogDown) / q11EdgeS001G014082F01LogDown)) + ((q11EdgeS001G014082F01LogK : Rat) * L2.hi)) = N3.frac (21002686100330476457403690761638677567252499989601557998024944165478753703926840934136587921724293998112859428868560528010478088749838693954740002769733797812412228132487) (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994570094325 : Int) * 7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 ≤ (21002686100323110325276226596476226169883507389247132376536237653361283843368137963071967976152856961810475348764322535474775755612828890240088714362024902572056517452153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379979985983260149658038097808852504767597091422957731848106119739420325229759803520568870293379364888484659486018156576949098767546422233713071249670635686497225801728 rfl
  have hInt115 : (21002686100323110325276226596476226169883507389247132376536237653361283843368137963071967976152856961810475348764322535474775755612828890240088714362024902572056517452153 : Int) * 1099511627776 < ((2994570094325 : Int)+1) * 7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5331543489655245830735686838037975964723595594199926652218894326416916793829949142524814737824394707413647823463001783630813056663350034158344481646329364313502774198271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogK : Rat) * L2.lo))) = N3.frac (2994570094325) 1099511627776 := root129_rdn_cert (2994570094325 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994570094327 : Int)-1) * 7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 < (21002686100330476457403690761638677567252499989601557998024944165478753703926840934136587921724293998112859428868560528010478088749838693954740002769733797812412228132487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2767604436225968322140160557628881760269954014368214886791860583102327724717754895522443538503129357545443105569608319243860654903139503217302070831836851077841957158911 rfl
  have hInt119 : (21002686100330476457403690761638677567252499989601557998024944165478753703926840934136587921724293998112859428868560528010478088749838693954740002769733797812412228132487 : Int) * 1099511627776 ≤ (2994570094327 : Int) * 7711523475638505980393724935846828469491192685622884384067000446156337119059708946045383608117774072302132482949019940207762155430896456392057552896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4943919039412537658253564378217946709221238671254669497275139863054009394341954050522940069614644714756689377379411620963901500527756953174755482064163148922158042841088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogUp - q11EdgeS001G014082F01LogDown) / q11EdgeS001G014082F01LogDown)) + ((q11EdgeS001G014082F01LogK : Rat) * L2.hi))) = N3.frac (2994570094327) 1099511627776 := root129_rup_cert (2994570094327 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082F01LogPositive.lo = N3.frac (2994570094325) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G014082F01LogPositive.hi = N3.frac (2994570094327) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994570094325 : Int) * 1099511627776 = (2994570094325 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogK : Rat) * L2.lo))) = q11EdgeS001G014082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994570094327 : Int) * 1099511627776 = (2994570094327 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082F01LogY * q11EdgeS001G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F01LogY) * q11EdgeS001G014082F01LogP6) / ((1 : Rat) - (q11EdgeS001G014082F01LogY ^ 2))))) + ((q11EdgeS001G014082F01LogUp - q11EdgeS001G014082F01LogDown) / q11EdgeS001G014082F01LogDown)) + ((q11EdgeS001G014082F01LogK : Rat) * L2.hi))) = q11EdgeS001G014082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082F01LogValue : QI := ⟨((2994570094325 : Rat) / 1099511627776), ((2994570094327 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082F01LogValue_exact : logI q11EdgeS001G014082F01LogArgument = q11EdgeS001G014082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082F01LogArgument q11EdgeS001G014082F01LogK q11EdgeS001G014082F01LogPositive q11EdgeS001G014082F01LogValue q11EdgeS001G014082F01LogK_exact q11EdgeS001G014082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01LogArgument = N3.frac (2388685718118312410698718716108503482521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (2388685718118312410698718716108503482521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388685718118312410698718716108503482520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F01LogPositive.lo = N3.frac (2994570094325) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082F01LogPositive.hi = N3.frac (2994570094327) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082F01LogValue.lo = N3.frac (2994570094325) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082F01LogValue.hi = N3.frac (2994570094327) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994570094325 : Int) * 1099511627776 = (2994570094325 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082F01LogPositive.lo = q11EdgeS001G014082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2994570094327 : Int) * 1099511627776 = (2994570094327 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082F01LogPositive.hi = q11EdgeS001G014082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082F01AtanMagnitude : Rat := ((48859516060843035461 : Rat) / 1197250357500000000)
def q11EdgeS001G014082F01AtanReduced : Rat := ((1197250357500000000 : Rat) / 48859516060843035461)
def q11EdgeS001G014082F01AtanRatio : Rat := ((1197250357500000000 : Rat) / 48859516060843035461)
def q11EdgeS001G014082F01AtanDown : Rat := ((13471180187 : Rat) / 549755813888)
def q11EdgeS001G014082F01AtanUp : Rat := ((26942360375 : Rat) / 1099511627776)
def q11EdgeS001G014082F01AtanIndex : Nat := 0
theorem q11EdgeS001G014082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082F01AtanArgument = q11EdgeS001G014082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082F01AtanArgument = N3.frac (48859516060843035461) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (48859516060843035461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48859516060843035461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082F01AtanMagnitude = N3.frac (48859516060843035461) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48859516060843035461 : Int) * 1197250357500000000 = (48859516060843035461 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082F01AtanArgument = q11EdgeS001G014082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082F01AtanMagnitude = q11EdgeS001G014082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G014082F01AtanMagnitude = N3.frac (48859516060843035461) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (48859516060843035461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47662265703343035460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (48859516060843035461 : Int) = (1197250357500000000 : Int) * 1 * (48859516060843035461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082F01AtanMagnitude) = N3.frac (1197250357500000000) (48859516060843035461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082F01AtanReduced = N3.frac (1197250357500000000) (48859516060843035461) := rfl
  have hInt14 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 48859516060843035461 = (1197250357500000000 : Int) * 48859516060843035461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082F01AtanMagnitude) = q11EdgeS001G014082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082F01AtanIndex_exact : atIdx q11EdgeS001G014082F01AtanReduced = q11EdgeS001G014082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G014082F01AtanReduced = N3.frac (1197250357500000000) (48859516060843035461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (48859516060843035461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48859516060843035460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 48859516060843035461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39281513200843035460 rfl
  have hBridge13 : q11EdgeS001G014082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082F01AtanIndex]
theorem q11EdgeS001G014082F01AtanRatio_exact : (q11EdgeS001G014082F01AtanReduced - (q11EdgeS001G014082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082F01AtanReduced * ((q11EdgeS001G014082F01AtanIndex : Rat) / 4)) = q11EdgeS001G014082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G014082F01AtanReduced = N3.frac (1197250357500000000) (48859516060843035461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 48859516060843035461) * (48859516060843035461 : Int) = (1197250357500000000 : Int) * 48859516060843035461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082F01AtanReduced - ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (48859516060843035461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 48859516060843035461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082F01AtanReduced * ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082F01AtanReduced * ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (48859516060843035461 : Int) = (1197250357500000000 : Int) * 48859516060843035461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F01AtanReduced - ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F01AtanReduced * ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (48859516060843035461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082F01AtanRatio = N3.frac (1197250357500000000) (48859516060843035461) := rfl
  have hInt35 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48859516060843035461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 48859516060843035461 = (1197250357500000000 : Int) * 48859516060843035461 := rfl
  have hBridge38 : ((q11EdgeS001G014082F01AtanReduced - ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F01AtanReduced * ((q11EdgeS001G014082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082F01AtanDown_exact : rdn q11EdgeS001G014082F01AtanRatio = q11EdgeS001G014082F01AtanDown := by
  have hBridge1 : q11EdgeS001G014082F01AtanRatio = N3.frac (1197250357500000000) (48859516060843035461) := rfl
  have hInt2 : 0 < (48859516060843035461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26942360374 : Int) * 48859516060843035461 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19748958281676777586 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((26942360374 : Int)+1) * 48859516060843035461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29110557779166257874 rfl
  have hBridge5 : (rdn q11EdgeS001G014082F01AtanRatio) = N3.frac (26942360374) 1099511627776 := root129_rdn_cert (26942360374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26942360374 : Int) * 549755813888 = (13471180187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082F01AtanRatio) = q11EdgeS001G014082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082F01AtanUp_exact : rup q11EdgeS001G014082F01AtanRatio = q11EdgeS001G014082F01AtanUp := by
  have hBridge1 : q11EdgeS001G014082F01AtanRatio = N3.frac (1197250357500000000) (48859516060843035461) := rfl
  have hInt2 : 0 < (48859516060843035461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26942360375 : Int)-1) * 48859516060843035461 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19748958281676777585 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (26942360375 : Int) * 48859516060843035461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29110557779166257875 rfl
  have hBridge5 : (rup q11EdgeS001G014082F01AtanRatio) = N3.frac (26942360375) 1099511627776 := root129_rup_cert (26942360375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F01AtanUp = N3.frac (26942360375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26942360375 : Int) * 1099511627776 = (26942360375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082F01AtanRatio) = q11EdgeS001G014082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082F01AtanH0 : Rat := ((8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G014082F01AtanH1 : Rat := ((9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G014082F01AtanH2 : Rat := ((19123439377918059899139695074664771261659628705606790536242802389912187437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G014082F01AtanH3 : Rat := ((9038820255446753844034555732315418985750872710735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G014082F01AtanH4 : Rat := ((3322912749679554638247263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G014082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F01AtanP1 : Rat := ((181472695630621354969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G014082F01AtanP2 : Rat := ((32932339259444139019235436252937500990961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G014082F01AtanP3 : Rat := ((5976320378833468515864768434397123535642134391287606041435209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G014082F01AtanP4 : Rat := ((1084538969099125742800439086421618451129841514221869143758513195544396857003703521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G014082F01AtanP5 : Rat := ((196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G014082F01AtanP6 : Rat := ((35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G014082F01AtanH6_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 6 0 = q11EdgeS001G014082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082F01AtanH5_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 5 1 = q11EdgeS001G014082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-181472695630621354969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH6)) = q11EdgeS001G014082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F01AtanDown ^ 2) 5 0 q11EdgeS001G014082F01AtanH6 q11EdgeS001G014082F01AtanH5 q11EdgeS001G014082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6d17b60c8436a4c : q11EdgeS001G014082F01AtanH4 = N3.frac (3322912749679554638247263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanH4_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 4 2 = q11EdgeS001G014082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH4 = N3.frac (3322912749679554638247263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6d17b60c8436a4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-181472695630621354969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-181472695630621354969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH5) = N3.frac (-181472695630621354969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-181472695630621354969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322912749679554638247263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH5)) = N3.frac (3322912749679554638247263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322912749679554638247263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322912749679554638247263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH5)) = q11EdgeS001G014082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F01AtanDown ^ 2) 4 1 q11EdgeS001G014082F01AtanH5 q11EdgeS001G014082F01AtanH4 q11EdgeS001G014082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7436b9045d02b91a : q11EdgeS001G014082F01AtanH3 = N3.frac (9038820255446753844034555732315418985750872710735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanH3_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 3 3 = q11EdgeS001G014082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH3 = N3.frac (9038820255446753844034555732315418985750872710735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7436b9045d02b91a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F01AtanH4 = N3.frac (3322912749679554638247263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6d17b60c8436a4c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-181472695630621354969 : Int) * (3322912749679554638247263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-603017934029708907249167159511742624315699847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH4) = N3.frac (-603017934029708907249167159511742624315699847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-603017934029708907249167159511742624315699847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038820255446753844034555732315418985750872710735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH4)) = N3.frac (9038820255446753844034555732315418985750872710735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038820255446753844034555732315418985750872710735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038820255446753844034555732315418985750872710735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH4)) = q11EdgeS001G014082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F01AtanDown ^ 2) 3 2 q11EdgeS001G014082F01AtanH4 q11EdgeS001G014082F01AtanH3 q11EdgeS001G014082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_458ebc11eca38f31 : q11EdgeS001G014082F01AtanH2 = N3.frac (19123439377918059899139695074664771261659628705606790536242802389912187437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanH2_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 2 4 = q11EdgeS001G014082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH2 = N3.frac (19123439377918059899139695074664771261659628705606790536242802389912187437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_458ebc11eca38f31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F01AtanH3 = N3.frac (9038820255446753844034555732315418985750872710735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7436b9045d02b91a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-181472695630621354969 : Int) * (9038820255446753844034555732315418985750872710735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1640299077076583925889635113428658506969073049904198933542951691892215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH3) = N3.frac (-1640299077076583925889635113428658506969073049904198933542951691892215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1640299077076583925889635113428658506969073049904198933542951691892215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19123439377918059899139695074664771261659628705606790536242802389912187437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH3)) = N3.frac (19123439377918059899139695074664771261659628705606790536242802389912187437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19123439377918059899139695074664771261659628705606790536242802389912187437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19123439377918059899139695074664771261659628705606790536242802389912187437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH3)) = q11EdgeS001G014082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F01AtanDown ^ 2) 2 3 q11EdgeS001G014082F01AtanH3 q11EdgeS001G014082F01AtanH2 q11EdgeS001G014082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_506e2f04a51e1f37 : q11EdgeS001G014082F01AtanH1 = N3.frac (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanH1_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 1 5 = q11EdgeS001G014082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH1 = N3.frac (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_506e2f04a51e1f37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F01AtanH2 = N3.frac (19123439377918059899139695074664771261659628705606790536242802389912187437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_458ebc11eca38f31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-181472695630621354969 : Int) * (19123439377918059899139695074664771261659628705606790536242802389912187437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3470382093639563071238526038528820247810516670384072582927678379342607613037667813447639324453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH2) = N3.frac (-3470382093639563071238526038528820247810516670384072582927678379342607613037667813447639324453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3470382093639563071238526038528820247810516670384072582927678379342607613037667813447639324453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH2)) = N3.frac (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH2)) = q11EdgeS001G014082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F01AtanDown ^ 2) 1 4 q11EdgeS001G014082F01AtanH2 q11EdgeS001G014082F01AtanH1 q11EdgeS001G014082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65c6757f287048e9 : q11EdgeS001G014082F01AtanH0 = N3.frac (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanH0_exact : hsum (-q11EdgeS001G014082F01AtanDown ^ 2) 0 6 = q11EdgeS001G014082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge8 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (-181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F01AtanH0 = N3.frac (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65c6757f287048e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F01AtanH1 = N3.frac (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_506e2f04a51e1f37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-181472695630621354969 : Int) * (9633502377627653972734425812343630134307360277555920416826576450662312795811336688735463338846427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1748217644832090395436207031494022214328317188637107881789004629052331346395002453215052444515578988756123568144345763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH1) = N3.frac (-1748217644832090395436207031494022214328317188637107881789004629052331346395002453215052444515578988756123568144345763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1748217644832090395436207031494022214328317188637107881789004629052331346395002453215052444515578988756123568144345763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH1)) = N3.frac (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F01AtanDown ^ 2)) * q11EdgeS001G014082F01AtanH1)) = q11EdgeS001G014082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F01AtanDown ^ 2) 0 5 q11EdgeS001G014082F01AtanH1 q11EdgeS001G014082F01AtanH0 q11EdgeS001G014082F01AtanH1_exact hBridge33
theorem q11EdgeS001G014082F01AtanP0_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_12e8b4f50b86e5d5 : q11EdgeS001G014082F01AtanP1 = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanP1_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP1 = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12e8b4f50b86e5d5
  have hBridge2 : q11EdgeS001G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge10 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (181472695630621354969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01AtanP0 * (q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181472695630621354969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (181472695630621354969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F01AtanP0 * (q11EdgeS001G014082F01AtanDown ^ 2)) = q11EdgeS001G014082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01AtanDown ^ 2) 0 q11EdgeS001G014082F01AtanP0 q11EdgeS001G014082F01AtanP1 q11EdgeS001G014082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a59a864c0bcc284 : q11EdgeS001G014082F01AtanP2 = N3.frac (32932339259444139019235436252937500990961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanP2_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP2 = N3.frac (32932339259444139019235436252937500990961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a59a864c0bcc284
  have hBridge2 : q11EdgeS001G014082F01AtanP1 = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12e8b4f50b86e5d5
  have hBridge3 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge10 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181472695630621354969 : Int) * (181472695630621354969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (32932339259444139019235436252937500990961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01AtanP1 * (q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (32932339259444139019235436252937500990961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32932339259444139019235436252937500990961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (32932339259444139019235436252937500990961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F01AtanP1 * (q11EdgeS001G014082F01AtanDown ^ 2)) = q11EdgeS001G014082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01AtanDown ^ 2) 1 q11EdgeS001G014082F01AtanP1 q11EdgeS001G014082F01AtanP2 q11EdgeS001G014082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd5cbb7618040b46 : q11EdgeS001G014082F01AtanP3 = N3.frac (5976320378833468515864768434397123535642134391287606041435209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanP3_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP3 = N3.frac (5976320378833468515864768434397123535642134391287606041435209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd5cbb7618040b46
  have hBridge2 : q11EdgeS001G014082F01AtanP2 = N3.frac (32932339259444139019235436252937500990961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a59a864c0bcc284
  have hBridge3 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge10 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32932339259444139019235436252937500990961 : Int) * (181472695630621354969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5976320378833468515864768434397123535642134391287606041435209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01AtanP2 * (q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (5976320378833468515864768434397123535642134391287606041435209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5976320378833468515864768434397123535642134391287606041435209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5976320378833468515864768434397123535642134391287606041435209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F01AtanP2 * (q11EdgeS001G014082F01AtanDown ^ 2)) = q11EdgeS001G014082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01AtanDown ^ 2) 2 q11EdgeS001G014082F01AtanP2 q11EdgeS001G014082F01AtanP3 q11EdgeS001G014082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da1f8dce699d30de : q11EdgeS001G014082F01AtanP4 = N3.frac (1084538969099125742800439086421618451129841514221869143758513195544396857003703521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanP4_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP4 = N3.frac (1084538969099125742800439086421618451129841514221869143758513195544396857003703521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da1f8dce699d30de
  have hBridge2 : q11EdgeS001G014082F01AtanP3 = N3.frac (5976320378833468515864768434397123535642134391287606041435209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd5cbb7618040b46
  have hBridge3 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge10 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5976320378833468515864768434397123535642134391287606041435209 : Int) * (181472695630621354969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1084538969099125742800439086421618451129841514221869143758513195544396857003703521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01AtanP3 * (q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (1084538969099125742800439086421618451129841514221869143758513195544396857003703521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1084538969099125742800439086421618451129841514221869143758513195544396857003703521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1084538969099125742800439086421618451129841514221869143758513195544396857003703521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F01AtanP3 * (q11EdgeS001G014082F01AtanDown ^ 2)) = q11EdgeS001G014082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01AtanDown ^ 2) 3 q11EdgeS001G014082F01AtanP3 q11EdgeS001G014082F01AtanP4 q11EdgeS001G014082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5b3cc68e87f9b77d : q11EdgeS001G014082F01AtanP5 = N3.frac (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanP5_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP5 = N3.frac (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5b3cc68e87f9b77d
  have hBridge2 : q11EdgeS001G014082F01AtanP4 = N3.frac (1084538969099125742800439086421618451129841514221869143758513195544396857003703521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da1f8dce699d30de
  have hBridge3 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge10 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1084538969099125742800439086421618451129841514221869143758513195544396857003703521 : Int) * (181472695630621354969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01AtanP4 * (q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F01AtanP4 * (q11EdgeS001G014082F01AtanDown ^ 2)) = q11EdgeS001G014082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01AtanDown ^ 2) 4 q11EdgeS001G014082F01AtanP4 q11EdgeS001G014082F01AtanP5 q11EdgeS001G014082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4bac8638ee7b8a5e : q11EdgeS001G014082F01AtanP6 = N3.frac (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanP6_exact : (q11EdgeS001G014082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G014082F01AtanP6 = N3.frac (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4bac8638ee7b8a5e
  have hBridge2 : q11EdgeS001G014082F01AtanP5 = N3.frac (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5b3cc68e87f9b77d
  have hBridge3 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13471180187 : Int) * (13471180187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (181472695630621354969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F01AtanDown ^ 2) = (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanDown) := pow_two q11EdgeS001G014082F01AtanDown
  have hBridge10 : (q11EdgeS001G014082F01AtanDown ^ 2) = N3.frac (181472695630621354969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196814210238873504899845625394390499835607651774155186104021621917309130493065302496399546864176145849 : Int) * (181472695630621354969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F01AtanP5 * (q11EdgeS001G014082F01AtanDown ^ 2)) = N3.frac (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F01AtanP5 * (q11EdgeS001G014082F01AtanDown ^ 2)) = q11EdgeS001G014082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F01AtanDown ^ 2) 5 q11EdgeS001G014082F01AtanP5 q11EdgeS001G014082F01AtanP6 q11EdgeS001G014082F01AtanP5_exact hBridge19
def q11EdgeS001G014082F01AtanSeries : QI := ⟨((462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Rat) / (45045 * 2 ^ 507)), ((462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G014082F01AtanShifted : QI := ⟨((462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Rat) / (45045 * 2 ^ 507)), ((462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G014082F01AtanPositive : QI := ⟨((556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G014082F01AtanValue : QI := ⟨((850085928155 : Rat) / 549755813888), ((212521482039 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0ffe151850673f1a : q11EdgeS001G014082F01AtanSeries.lo = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a299a4009a45e87 : q11EdgeS001G014082F01AtanSeries.hi = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanSeries_exact : atser q11EdgeS001G014082F01AtanRatio = q11EdgeS001G014082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082F01AtanRatio q11EdgeS001G014082F01AtanDown q11EdgeS001G014082F01AtanUp q11EdgeS001G014082F01AtanH0 q11EdgeS001G014082F01AtanP6 q11EdgeS001G014082F01AtanSeries
    q11EdgeS001G014082F01AtanDown_exact q11EdgeS001G014082F01AtanUp_exact q11EdgeS001G014082F01AtanH0_exact q11EdgeS001G014082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01AtanDown = N3.frac (13471180187) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082F01AtanUp = N3.frac (26942360375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F01AtanH0 = N3.frac (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65c6757f287048e9
  have hBridge7 : q11EdgeS001G014082F01AtanP6 = N3.frac (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4bac8638ee7b8a5e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13471180187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13471180187 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13471180187 : Int) * (8736040676467607619719563725576353775200154663429780345202424540696478928700826422734012632238763313516521699562295170397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (117684778073656512914056417356268082132178975461330910452052921976992982124977558556460517342422545802426236416299157271697855324239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanH0) = N3.frac (117684778073656512914056417356268082132178975461330910452052921976992982124977558556460517342422545802426236416299157271697855324239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13471180187 : Int) * (35716405270460212636262733540415190812702509548309542085805414303801630452249750800983929684700184629415469156184544873681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) = N3.frac (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) / (13 : Rat)) = N3.frac (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((117684778073656512914056417356268082132178975461330910452052921976992982124977558556460517342422545802426236416299157271697855324239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanH0) - ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) / (13 : Rat))) = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((117684778073656512914056417356268082132178975461330910452052921976992982124977558556460517342422545802426236416299157271697855324239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (481142131030285992837429573796101482229902474552365822689344551106698922926642692565902093673934284215023605488102849417943904958347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (462384542063798055723819466601419804355800643292704404263931310077937533751646204177889882563176291440693035442288167083742414984841208423414251778297022563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanH0) + ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) / (13 : Rat))) = N3.frac (462384542063798055723819466601419804355800643292704404263931310077937533751646204177889882563176291440693035442288167083742414984841208423414251778297022563) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26942360375 : Int) * 549755813888 - (13471180187 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G014082F01AtanUp - q11EdgeS001G014082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((462384542063798055723819466601419804355800643292704404263931310077937533751646204177889882563176291440693035442288167083742414984841208423414251778297022563 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanH0) + ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F01AtanUp - q11EdgeS001G014082F01AtanDown)) = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082F01AtanSeries.lo = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ffe151850673f1a
  have hBridge52 : q11EdgeS001G014082F01AtanSeries.hi = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a299a4009a45e87
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanH0) - ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) / (13 : Rat))) = q11EdgeS001G014082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanH0) + ((q11EdgeS001G014082F01AtanDown * q11EdgeS001G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F01AtanUp - q11EdgeS001G014082F01AtanDown)) = q11EdgeS001G014082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_377579d8b9c2d92f : q11EdgeS001G014082F01AtanShifted.lo = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dc7453c0fbad0c5 : q11EdgeS001G014082F01AtanShifted.hi = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanShifted_exact : atanS q11EdgeS001G014082F01AtanReduced = q11EdgeS001G014082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082F01AtanReduced q11EdgeS001G014082F01AtanRatio q11EdgeS001G014082F01AtanIndex q11EdgeS001G014082F01AtanSeries q11EdgeS001G014082F01AtanShifted
    q11EdgeS001G014082F01AtanIndex_exact q11EdgeS001G014082F01AtanRatio_exact q11EdgeS001G014082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01AtanSeries.lo = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ffe151850673f1a
  have hBridge5 : q11EdgeS001G014082F01AtanSeries.hi = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a299a4009a45e87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082F01AtanSeries.lo) = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082F01AtanSeries.hi) = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082F01AtanShifted.lo = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_377579d8b9c2d92f
  have hBridge17 : q11EdgeS001G014082F01AtanShifted.hi = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dc7453c0fbad0c5
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082F01AtanSeries.lo) = q11EdgeS001G014082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082F01AtanSeries.hi) = q11EdgeS001G014082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e818b474563a272d : q11EdgeS001G014082F01AtanPositive.lo = N3.frac (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb3747cf640be53f : q11EdgeS001G014082F01AtanPositive.hi = N3.frac (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F01AtanPositive_exact : atanP q11EdgeS001G014082F01AtanMagnitude = q11EdgeS001G014082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082F01AtanMagnitude q11EdgeS001G014082F01AtanReduced q11EdgeS001G014082F01AtanShifted q11EdgeS001G014082F01AtanPositive
    q11EdgeS001G014082F01AtanReduced_exact q11EdgeS001G014082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01AtanMagnitude = N3.frac (48859516060843035461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (48859516060843035461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47662265703343035460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082F01AtanShifted.lo = N3.frac (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_377579d8b9c2d92f
  have hBridge24 : q11EdgeS001G014082F01AtanShifted.hi = N3.frac (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dc7453c0fbad0c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (462384542080963480949525505427418833556976568126987314827449819048939819548316720532276643104963301744952678489272347273239944443865311702768932053153204323 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F01AtanShifted.hi) = N3.frac (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (462384542063798055720485151633379922425437256346297420992078085929289638600409046438720459027294657581211333933127802494132301398808655676947900516935677853 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F01AtanShifted.lo) = N3.frac (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082F01AtanPositive.lo = N3.frac (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e818b474563a272d
  have hBridge46 : q11EdgeS001G014082F01AtanPositive.hi = N3.frac (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb3747cf640be53f
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F01AtanShifted.hi) = q11EdgeS001G014082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F01AtanShifted.lo) = q11EdgeS001G014082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082F01AtanValue_exact : atanI q11EdgeS001G014082F01AtanArgument = q11EdgeS001G014082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082F01AtanArgument q11EdgeS001G014082F01AtanMagnitude q11EdgeS001G014082F01AtanPositive q11EdgeS001G014082F01AtanValue
    q11EdgeS001G014082F01AtanMagnitude_exact q11EdgeS001G014082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01AtanArgument = N3.frac (48859516060843035461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (48859516060843035461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48859516060843035461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F01AtanPositive.lo = N3.frac (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e818b474563a272d
  have hBridge10 : q11EdgeS001G014082F01AtanPositive.hi = N3.frac (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb3747cf640be53f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700171856310 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195786508655327099362950636977882466225374982235852214916635796421191407538145042108038014543655942098777791559026823155920585454745496353736356384697425742201263275114496 rfl
  have hInt13 : (556643922240228130138699995770269225908521603273503850541475516492691233402406719108710078619973993456992982078322975417553967501537166031233289643849829181302274651663721 : Int) * 1099511627776 < ((1700171856310 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164198549774071607997264523895162464955285762305187466338918060209400259598203994329259107792331247253911882968624405844592576950306768124015556518777774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G014082F01AtanPositive.lo) = N3.frac (1700171856310) 1099511627776 := root129_rdn_cert (1700171856310 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700171856312 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195786510704291540245231595190839060405264647881358506022201332406775567529973264434593884614762108619173971502621911446101219630125334834863336008795967210190240871350271 rfl
  have hInt17 : (556643922240555534643922474197220733588914356014604035635828140686581165789777087766511249084822697336760593799243339235623027351933003048310383797859219960592584509149847 : Int) * 1099511627776 ≤ (1700171856312 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164198547725107167114983565682205870775396096659681175233352524223816099606375772002703237721225080733515703025029317554411942774926929642888576894679232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G014082F01AtanPositive.hi) = N3.frac (1700171856312) 1099511627776 := root129_rup_cert (1700171856312 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082F01AtanValue.lo = N3.frac (850085928155) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082F01AtanValue.hi = N3.frac (212521482039) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700171856310 : Int) * 549755813888 = (850085928155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082F01AtanPositive.lo) = q11EdgeS001G014082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700171856312 : Int) * 137438953472 = (212521482039 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082F01AtanPositive.hi) = q11EdgeS001G014082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082F01 : EV := ⟨⟨((1714644322279 : Rat) / 1099511627776), ((428661080571 : Rat) / 274877906944)⟩, ⟨((2994570094325 : Rat) / 2199023255552), ((2994570094327 : Rat) / 2199023255552)⟩, ⟨((850085928155 : Rat) / 549755813888), ((212521482039 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G014082F01AtU_exact : edge q11EdgeS001G014082F01U q11EdgeS001G014082Y = q11EdgeS001G014082F01 := by
  refine q11Edge082_exact q11EdgeS001G014082F01U q11EdgeS001G014082Y q11EdgeS001G014082F01LogArgument q11EdgeS001G014082F01AtanArgument q11EdgeS001G014082F01LogValue q11EdgeS001G014082F01AtanValue q11EdgeS001G014082F01
    q11EdgeS001G014082F01LogArgument_exact q11EdgeS001G014082F01AtanArgument_exact q11EdgeS001G014082F01LogValue_exact q11EdgeS001G014082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F01U = N3.frac (48859516060843035461) (12521866988326445000) := rfl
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
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (48859516060843035461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48859516060843035461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082F01LogValue.lo = N3.frac (2994570094325) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082F01LogValue.hi = N3.frac (2994570094327) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994570094325 : Int) * (2199023255552 : Int) = (2994570094325 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) = N3.frac (2994570094325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2994570094327 : Int) * (2199023255552 : Int) = (2994570094327 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) = N3.frac (2994570094327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082F01AtanValue.lo = N3.frac (850085928155) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082F01AtanValue.hi = N3.frac (212521482039) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994570094325 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795546838773 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) - (1 : Rat)) = N3.frac (795546838773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48859516060843035461 : Int) * (795546838773 : Int) * (27535876710258736664034672640000 : Int) = (38870033546182298390352088729353 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) - (1 : Rat))) = N3.frac (38870033546182298390352088729353) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (850085928155 : Int) * (43024807359779276037554176 : Int) = (6361035508683081658828125 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.lo) = N3.frac (6361035508683081658828125) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((38870033546182298390352088729353 : Int) * 43024807359779276037554176 + (6361035508683081658828125 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (42941096271739470652002088729353 : Int) * 27535876710258736664034672640000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.lo)) = N3.frac (42941096271739470652002088729353) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2994570094327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795546838775 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) - (1 : Rat)) = N3.frac (795546838775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1101435068410349466561386905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (48859516060843035461 : Int) * (795546838775 : Int) * (1101435068410349466561386905600 : Int) = (1554801341851200696898950992011 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) - (1 : Rat))) = N3.frac (1554801341851200696898950992011) (1101435068410349466561386905600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (212521482039 : Int) * (10756201839944819009388544 : Int) = (1590258877172641118390625 : Int) * 2504373397665289 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.hi) = N3.frac (1590258877172641118390625) (10756201839944819009388544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1101435068410349466561386905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1101435068410349466561386905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1554801341851200696898950992011 : Int) * 10756201839944819009388544 + (1590258877172641118390625 : Int) * 1101435068410349466561386905600) * (1101435068410349466561386905600 : Int) = (1717643850873679147422150992011 : Int) * 1101435068410349466561386905600 * 10756201839944819009388544 := rfl
  have hBridge77 : ((q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.hi)) = N3.frac (1717643850873679147422150992011) (1101435068410349466561386905600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1714644322279 : Int) * 27535876710258736664034672640000 ≤ (42941096271739470652002088729353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6498629528936029592476794748928 rfl
  have hInt80 : (42941096271739470652002088729353 : Int) * 1099511627776 < ((1714644322279 : Int)+1) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21037247181322707071557877891071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.lo))) = N3.frac (1714644322279) 1099511627776 := root129_rdn_cert (1714644322279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1101435068410349466561386905600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1714644322284 : Int)-1) * 1101435068410349466561386905600 < (1717643850873679147422150992011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362555900737290296205284212735 rfl
  have hInt84 : (1717643850873679147422150992011 : Int) * 1099511627776 ≤ (1714644322284 : Int) * 1101435068410349466561386905600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738879167673059170356102692864 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.hi))) = N3.frac (1714644322284) 1099511627776 := root129_rup_cert (1714644322284 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082F01.g.lo = N3.frac (1714644322279) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1714644322279 : Int) * 1099511627776 = (1714644322279 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.lo))) = q11EdgeS001G014082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082F01.g.hi = N3.frac (428661080571) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1714644322284 : Int) * 274877906944 = (428661080571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F01AtanValue.hi))) = q11EdgeS001G014082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082F01.l.lo = N3.frac (2994570094325) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994570094325 : Int) * 2199023255552 = (2994570094325 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.lo) = q11EdgeS001G014082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082F01.l.hi = N3.frac (2994570094327) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2994570094327 : Int) * 2199023255552 = (2994570094327 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F01LogValue.hi) = q11EdgeS001G014082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082F01.a.lo = N3.frac (850085928155) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850085928155 : Int) * 549755813888 = (850085928155 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082F01AtanValue.lo = q11EdgeS001G014082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082F01.a.hi = N3.frac (212521482039) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212521482039 : Int) * 137438953472 = (212521482039 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G014082F01AtanValue.hi = q11EdgeS001G014082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082F01_exact : edge (q11EdgeS001G014082X + frequencyEdge 1) q11EdgeS001G014082Y = q11EdgeS001G014082F01 := by
  rw [q11EdgeS001G014082F01U_exact]
  exact q11EdgeS001G014082F01AtU_exact

end Li2Lean.P0.Q11Data
end
