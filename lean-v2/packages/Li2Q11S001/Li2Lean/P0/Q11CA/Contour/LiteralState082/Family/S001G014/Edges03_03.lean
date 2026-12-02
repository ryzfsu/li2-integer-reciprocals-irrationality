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
def q11EdgeS001G014082P03U : Rat := ((5562637177662334959 : Rat) / 3130466747081611250)
def q11EdgeS001G014082P03LogArgument : Rat := ((31032520396469554825449654083913531681 : Rat) / 9799822054583724617618867896126562500)
def q11EdgeS001G014082P03AtanArgument : Rat := ((1854212392554111653 : Rat) / 99770863125000000)
theorem q11EdgeS001G014082P03U_exact : q11EdgeS001G014082X - pinnedEdge 3 = q11EdgeS001G014082P03U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (20 : Int) * 12521866988326445000) * (3130466747081611250 : Int) = (5562637177662334959 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 3) = N3.frac (5562637177662334959) (3130466747081611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P03U = N3.frac (5562637177662334959) (3130466747081611250) := rfl
  have hInt9 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5562637177662334959 : Int) * 3130466747081611250 = (5562637177662334959 : Int) * 3130466747081611250 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 3) = q11EdgeS001G014082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P03LogArgument_exact : q11EdgeS001G014082P03U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P03LogArgument := by
  have hBridge1 : q11EdgeS001G014082P03U = N3.frac (5562637177662334959) (3130466747081611250) := rfl
  have hInt2 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5562637177662334959 : Int) * (5562637177662334959 : Int) * (9799822054583724617618867896126562500 : Int) = (30942932370311187462559029083913531681 : Int) * 3130466747081611250 * 3130466747081611250 := rfl
  have hBridge6 : (q11EdgeS001G014082P03U * q11EdgeS001G014082P03U) = N3.frac (30942932370311187462559029083913531681) (9799822054583724617618867896126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03U ^ 2) = (q11EdgeS001G014082P03U * q11EdgeS001G014082P03U) := pow_two q11EdgeS001G014082P03U
  have hBridge8 : (q11EdgeS001G014082P03U ^ 2) = N3.frac (30942932370311187462559029083913531681) (9799822054583724617618867896126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((30942932370311187462559029083913531681 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 9799822054583724617618867896126562500) * (9799822054583724617618867896126562500 : Int) = (31032520396469554825449654083913531681 : Int) * 9799822054583724617618867896126562500 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P03U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (31032520396469554825449654083913531681) (9799822054583724617618867896126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P03LogArgument = N3.frac (31032520396469554825449654083913531681) (9799822054583724617618867896126562500) := rfl
  have hInt23 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31032520396469554825449654083913531681 : Int) * 9799822054583724617618867896126562500 = (31032520396469554825449654083913531681 : Int) * 9799822054583724617618867896126562500 := rfl
  have hBridge26 : ((q11EdgeS001G014082P03U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P03AtanArgument_exact : q11EdgeS001G014082P03U / q11EdgeS001G014082Y = q11EdgeS001G014082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P03U = N3.frac (5562637177662334959) (3130466747081611250) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99770863125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5562637177662334959 : Int) * 2504373397665289 * (99770863125000000 : Int) = (1854212392554111653 : Int) * 3130466747081611250 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P03U / q11EdgeS001G014082Y) = N3.frac (1854212392554111653) (99770863125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P03AtanArgument = N3.frac (1854212392554111653) (99770863125000000) := rfl
  have hInt10 : (99770863125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (99770863125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1854212392554111653 : Int) * 99770863125000000 = (1854212392554111653 : Int) * 99770863125000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P03U / q11EdgeS001G014082Y) = q11EdgeS001G014082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P03LogK : Int := 2
def q11EdgeS001G014082P03LogDown : Rat := ((435219854313 : Rat) / 549755813888)
def q11EdgeS001G014082P03LogUp : Rat := ((870439708627 : Rat) / 1099511627776)
def q11EdgeS001G014082P03LogY : Rat := ((-114535959575 : Rat) / 984975668201)
theorem q11EdgeS001G014082P03LogK_exact : logRed q11EdgeS001G014082P03LogArgument = q11EdgeS001G014082P03LogK := by
  have hBridge1 : q11EdgeS001G014082P03LogArgument = N3.frac (31032520396469554825449654083913531681) (9799822054583724617618867896126562500) := rfl
  have hInt2 : (9799822054583724617618867896126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2537514900219504126566971719375456279 : Int) * 31032520396469554825449654083913531681 + (8035399261211596351867646711180844766 : Int) * 9799822054583724617618867896126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P03LogArgument.num = (31032520396469554825449654083913531681 : Int) ∧ q11EdgeS001G014082P03LogArgument.den = (9799822054583724617618867896126562500 : Nat) := N3.canonical hInt2 (-2537514900219504126566971719375456279) (8035399261211596351867646711180844766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 31032520396469554825449654083913531681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (31032520396469554825449654083913531681 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 31032520396469554825449654083913531681 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 9799822054583724617618867896126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9799822054583724617618867896126562500 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9799822054583724617618867896126562500 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31032520396469554825449654083913531681 : Int) * 1 * (39199288218334898470475471584506250000 : Int) = (31032520396469554825449654083913531681 : Int) * 9799822054583724617618867896126562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P03LogArgument / pow2z (2 : Int)) = N3.frac (31032520396469554825449654083913531681) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39199288218334898470475471584506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39199288218334898470475471584506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (31032520396469554825449654083913531681 : Int) * 3 ≤ (4 : Int) * 39199288218334898470475471584506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63699591683930929405552924086284404957 rfl
  have hBridge42 : (q11EdgeS001G014082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (39199288218334898470475471584506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39199288218334898470475471584506249999 rfl
  have hInt45 : (2 : Int) * 39199288218334898470475471584506250000 ≤ (31032520396469554825449654083913531681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14698984752738867535398019082728095043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 122 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31032520396469554825449654083913531681 : Int) - (Nat.log2 9799822054583724617618867896126562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G014082P03LogDown_exact : rdn (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK) = q11EdgeS001G014082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogArgument = N3.frac (31032520396469554825449654083913531681) (9799822054583724617618867896126562500) := rfl
  have hInt10 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31032520396469554825449654083913531681 : Int) * 1 * (39199288218334898470475471584506250000 : Int) = (31032520396469554825449654083913531681 : Int) * 9799822054583724617618867896126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK) = N3.frac (31032520396469554825449654083913531681) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39199288218334898470475471584506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870439708626 : Int) * 39199288218334898470475471584506250000 ≤ (31032520396469554825449654083913531681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137414228262163242330528933343071456 rfl
  have hInt18 : (31032520396469554825449654083913531681 : Int) * 1099511627776 < ((870439708626 : Int)+1) * 39199288218334898470475471584506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39061873990072735228144942651163178543 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK)) = N3.frac (870439708626) 1099511627776 := root129_rdn_cert (870439708626 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P03LogDown = N3.frac (435219854313) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870439708626 : Int) * 549755813888 = (435219854313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK)) = q11EdgeS001G014082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P03LogUp_exact : rup (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK) = q11EdgeS001G014082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogArgument = N3.frac (31032520396469554825449654083913531681) (9799822054583724617618867896126562500) := rfl
  have hInt10 : (9799822054583724617618867896126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31032520396469554825449654083913531681 : Int) * 1 * (39199288218334898470475471584506250000 : Int) = (31032520396469554825449654083913531681 : Int) * 9799822054583724617618867896126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK) = N3.frac (31032520396469554825449654083913531681) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39199288218334898470475471584506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870439708627 : Int)-1) * 39199288218334898470475471584506250000 < (31032520396469554825449654083913531681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137414228262163242330528933343071455 rfl
  have hInt18 : (31032520396469554825449654083913531681 : Int) * 1099511627776 ≤ (870439708627 : Int) * 39199288218334898470475471584506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39061873990072735228144942651163178544 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK)) = N3.frac (870439708627) 1099511627776 := root129_rup_cert (870439708627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P03LogUp = N3.frac (870439708627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870439708627 : Int) * 1099511627776 = (870439708627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P03LogArgument / pow2z q11EdgeS001G014082P03LogK)) = q11EdgeS001G014082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P03LogY_exact : logCoordinate q11EdgeS001G014082P03LogDown = q11EdgeS001G014082P03LogY := by
  have hBridge1 : q11EdgeS001G014082P03LogDown = N3.frac (435219854313) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435219854313 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114535959575 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P03LogDown - (1 : Rat)) = N3.frac (-114535959575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435219854313 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984975668201 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P03LogDown + (1 : Rat)) = N3.frac (984975668201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114535959575 : Int) * 549755813888 * (984975668201 : Int) = (-114535959575 : Int) * 549755813888 * (984975668201 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P03LogDown - (1 : Rat)) / (q11EdgeS001G014082P03LogDown + (1 : Rat))) = N3.frac (-114535959575) (984975668201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P03LogDown = ((q11EdgeS001G014082P03LogDown - (1 : Rat)) / (q11EdgeS001G014082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P03LogDown = N3.frac (-114535959575) (984975668201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt23 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114535959575 : Int) * 984975668201 = (-114535959575 : Int) * 984975668201 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P03LogDown = q11EdgeS001G014082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P03LogH0 : Rat := ((85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724 : Rat) / 85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099)
def q11EdgeS001G014082P03LogH1 : Rat := ((29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833 : Rat) / 87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499)
def q11EdgeS001G014082P03LogH2 : Rat := ((91286559529779600247659862922648241737331317338814245922277361526134789024 : Rat) / 452020584567448796705786045669134845754192633598578156637322154428391554495)
def q11EdgeS001G014082P03LogH3 : Rat := ((13453421589716423440660365226953013340842873419257 : Rat) / 93183110581951820916531205499324213581589489167299)
def q11EdgeS001G014082P03LogH4 : Rat := ((10790014110749965175966036 : Rat) / 96047529627852637815063699)
def q11EdgeS001G014082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P03LogP1 : Rat := ((13118486035766034180625 : Rat) / 970177066948006442576401)
def q11EdgeS001G014082P03LogP2 : Rat := ((172094675870588438627310268509635815125390625 : Rat) / 941243541231836574914456621205295086682722112801)
def q11EdgeS001G014082P03LogP3 : Rat := ((2257621602237996303385275500176227424943706299539154464054931640625 : Rat) / 913172898116058175163204132664918880311500269896117488156206372582609201)
def q11EdgeS001G014082P03LogP4 : Rat := ((29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625 : Rat) / 885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601)
def q11EdgeS001G014082P03LogP5 : Rat := ((388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625 : Rat) / 859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001)
def q11EdgeS001G014082P03LogP6 : Rat := ((5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625 : Rat) / 833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401)
theorem q11EdgeS001G014082P03LogH6_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 6 0 = q11EdgeS001G014082P03LogH6 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P03LogH5_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 5 1 = q11EdgeS001G014082P03LogH5 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13118486035766034180625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970177066948006442576401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH6)) = q11EdgeS001G014082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 5 0 q11EdgeS001G014082P03LogH6 q11EdgeS001G014082P03LogH5 q11EdgeS001G014082P03LogH6_exact hBridge32
theorem q11EdgeS001G014082P03LogH4_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 4 2 = q11EdgeS001G014082P03LogH4 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH4 = N3.frac (10790014110749965175966036) (96047529627852637815063699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10671947736428070868340411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13118486035766034180625 : Int) * (1 : Int) * (10671947736428070868340411 : Int) = (13118486035766034180625 : Int) * 970177066948006442576401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH5) = N3.frac (13118486035766034180625) (10671947736428070868340411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10671947736428070868340411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96047529627852637815063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10671947736428070868340411 + (13118486035766034180625 : Int) * 9) * (96047529627852637815063699 : Int) = (10790014110749965175966036 : Int) * 9 * 10671947736428070868340411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH5)) = N3.frac (10790014110749965175966036) (96047529627852637815063699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96047529627852637815063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96047529627852637815063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10790014110749965175966036 : Int) * 96047529627852637815063699 = (10790014110749965175966036 : Int) * 96047529627852637815063699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH5)) = q11EdgeS001G014082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 4 1 q11EdgeS001G014082P03LogH5 q11EdgeS001G014082P03LogH4 q11EdgeS001G014082P03LogH5_exact hBridge32
theorem q11EdgeS001G014082P03LogH3_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 3 3 = q11EdgeS001G014082P03LogH3 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH3 = N3.frac (13453421589716423440660365226953013340842873419257) (93183110581951820916531205499324213581589489167299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P03LogH4 = N3.frac (10790014110749965175966036) (96047529627852637815063699) := rfl
  have hInt19 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96047529627852637815063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93183110581951820916531205499324213581589489167299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13118486035766034180625 : Int) * (10790014110749965175966036 : Int) * (93183110581951820916531205499324213581589489167299 : Int) = (141548649437591881155907298478125686330089252500 : Int) * 970177066948006442576401 * 96047529627852637815063699 := rfl
  have hBridge23 : ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH4) = N3.frac (141548649437591881155907298478125686330089252500) (93183110581951820916531205499324213581589489167299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93183110581951820916531205499324213581589489167299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93183110581951820916531205499324213581589489167299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93183110581951820916531205499324213581589489167299 + (141548649437591881155907298478125686330089252500 : Int) * 7) * (93183110581951820916531205499324213581589489167299 : Int) = (13453421589716423440660365226953013340842873419257 : Int) * 7 * 93183110581951820916531205499324213581589489167299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH4)) = N3.frac (13453421589716423440660365226953013340842873419257) (93183110581951820916531205499324213581589489167299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93183110581951820916531205499324213581589489167299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93183110581951820916531205499324213581589489167299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13453421589716423440660365226953013340842873419257 : Int) * 93183110581951820916531205499324213581589489167299 = (13453421589716423440660365226953013340842873419257 : Int) * 93183110581951820916531205499324213581589489167299 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH4)) = q11EdgeS001G014082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 3 2 q11EdgeS001G014082P03LogH4 q11EdgeS001G014082P03LogH3 q11EdgeS001G014082P03LogH4_exact hBridge32
theorem q11EdgeS001G014082P03LogH2_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 2 4 = q11EdgeS001G014082P03LogH2 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH2 = N3.frac (91286559529779600247659862922648241737331317338814245922277361526134789024) (452020584567448796705786045669134845754192633598578156637322154428391554495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P03LogH3 = N3.frac (13453421589716423440660365226953013340842873419257) (93183110581951820916531205499324213581589489167299) := rfl
  have hInt19 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93183110581951820916531205499324213581589489167299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90404116913489759341157209133826969150838526719715631327464430885678310899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13118486035766034180625 : Int) * (13453421589716423440660365226953013340842873419257 : Int) * (90404116913489759341157209133826969150838526719715631327464430885678310899 : Int) = (176488523257968181300530757764254517298558123819722918962586128091295625 : Int) * 970177066948006442576401 * 93183110581951820916531205499324213581589489167299 := rfl
  have hBridge23 : ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH3) = N3.frac (176488523257968181300530757764254517298558123819722918962586128091295625) (90404116913489759341157209133826969150838526719715631327464430885678310899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90404116913489759341157209133826969150838526719715631327464430885678310899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452020584567448796705786045669134845754192633598578156637322154428391554495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90404116913489759341157209133826969150838526719715631327464430885678310899 + (176488523257968181300530757764254517298558123819722918962586128091295625 : Int) * 5) * (452020584567448796705786045669134845754192633598578156637322154428391554495 : Int) = (91286559529779600247659862922648241737331317338814245922277361526134789024 : Int) * 5 * 90404116913489759341157209133826969150838526719715631327464430885678310899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH3)) = N3.frac (91286559529779600247659862922648241737331317338814245922277361526134789024) (452020584567448796705786045669134845754192633598578156637322154428391554495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452020584567448796705786045669134845754192633598578156637322154428391554495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452020584567448796705786045669134845754192633598578156637322154428391554495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91286559529779600247659862922648241737331317338814245922277361526134789024 : Int) * 452020584567448796705786045669134845754192633598578156637322154428391554495 = (91286559529779600247659862922648241737331317338814245922277361526134789024 : Int) * 452020584567448796705786045669134845754192633598578156637322154428391554495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH3)) = q11EdgeS001G014082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 2 3 q11EdgeS001G014082P03LogH3 q11EdgeS001G014082P03LogH2 q11EdgeS001G014082P03LogH3_exact hBridge32
theorem q11EdgeS001G014082P03LogH1_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 1 5 = q11EdgeS001G014082P03LogH1 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH1 = N3.frac (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833) (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P03LogH2 = N3.frac (91286559529779600247659862922648241737331317338814245922277361526134789024) (452020584567448796705786045669134845754192633598578156637322154428391554495) := rfl
  have hInt19 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452020584567448796705786045669134845754192633598578156637322154428391554495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13118486035766034180625 : Int) * (91286559529779600247659862922648241737331317338814245922277361526134789024 : Int) * (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) = (239508291288907695461655690908666282923227137658348314148448337792278900681934968494661416692000 : Int) * 970177066948006442576401 * 452020584567448796705786045669134845754192633598578156637322154428391554495 := rfl
  have hBridge23 : ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH2) = N3.frac (239508291288907695461655690908666282923227137658348314148448337792278900681934968494661416692000) (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 + (239508291288907695461655690908666282923227137658348314148448337792278900681934968494661416692000 : Int) * 3) * (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) = (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833 : Int) * 3 * 87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH2)) = N3.frac (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833) (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833 : Int) * 87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 = (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833 : Int) * 87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH2)) = q11EdgeS001G014082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 1 4 q11EdgeS001G014082P03LogH2 q11EdgeS001G014082P03LogH1 q11EdgeS001G014082P03LogH2_exact hBridge32
theorem q11EdgeS001G014082P03LogH0_exact : hsum (q11EdgeS001G014082P03LogY ^ 2) 0 6 = q11EdgeS001G014082P03LogH0 := by
  have hBridge1 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt2 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge6 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge8 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P03LogH0 = N3.frac (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724) (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P03LogH1 = N3.frac (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833) (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499) := rfl
  have hInt19 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13118486035766034180625 : Int) * (29475508620340292964817811074809923299604759358649517458551498778569367802714025646116886562856833 : Int) * (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) = (386674048233035497301258701434138982944384226838411079461149911667894938564889654511692523639534898825981261626337460625 : Int) * 970177066948006442576401 * 87708000987154155808068466151703771050044596662973507433209151322331266706096272032866675438494499 := rfl
  have hBridge23 : ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH1) = N3.frac (386674048233035497301258701434138982944384226838411079461149911667894938564889654511692523639534898825981261626337460625) (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 + (386674048233035497301258701434138982944384226838411079461149911667894938564889654511692523639534898825981261626337460625 : Int) * 1) * (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) = (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724 : Int) * 1 * 85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH1)) = N3.frac (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724) (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724 : Int) * 85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 = (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724 : Int) * 85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P03LogY ^ 2) * q11EdgeS001G014082P03LogH1)) = q11EdgeS001G014082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 0 5 q11EdgeS001G014082P03LogH1 q11EdgeS001G014082P03LogH0 q11EdgeS001G014082P03LogH1_exact hBridge32
theorem q11EdgeS001G014082P03LogP0_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P03LogP0 := by
  have hBridge1 : q11EdgeS001G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P03LogP1_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P03LogP1 := by
  have hBridge1 : q11EdgeS001G014082P03LogP1 = N3.frac (13118486035766034180625) (970177066948006442576401) := rfl
  have hBridge2 : q11EdgeS001G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt4 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge8 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge10 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13118486035766034180625 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 1 * 970177066948006442576401 := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogP0 * (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13118486035766034180625 : Int) * 970177066948006442576401 = (13118486035766034180625 : Int) * 970177066948006442576401 := rfl
  have hBridge19 : (q11EdgeS001G014082P03LogP0 * (q11EdgeS001G014082P03LogY ^ 2)) = q11EdgeS001G014082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 0 q11EdgeS001G014082P03LogP0 q11EdgeS001G014082P03LogP1 q11EdgeS001G014082P03LogP0_exact hBridge19
theorem q11EdgeS001G014082P03LogP2_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P03LogP2 := by
  have hBridge1 : q11EdgeS001G014082P03LogP2 = N3.frac (172094675870588438627310268509635815125390625) (941243541231836574914456621205295086682722112801) := rfl
  have hBridge2 : q11EdgeS001G014082P03LogP1 = N3.frac (13118486035766034180625) (970177066948006442576401) := rfl
  have hBridge3 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt4 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge8 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge10 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge9.trans hBridge8
  have hInt11 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941243541231836574914456621205295086682722112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13118486035766034180625 : Int) * (13118486035766034180625 : Int) * (941243541231836574914456621205295086682722112801 : Int) = (172094675870588438627310268509635815125390625 : Int) * 970177066948006442576401 * 970177066948006442576401 := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogP1 * (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (172094675870588438627310268509635815125390625) (941243541231836574914456621205295086682722112801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941243541231836574914456621205295086682722112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941243541231836574914456621205295086682722112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172094675870588438627310268509635815125390625 : Int) * 941243541231836574914456621205295086682722112801 = (172094675870588438627310268509635815125390625 : Int) * 941243541231836574914456621205295086682722112801 := rfl
  have hBridge19 : (q11EdgeS001G014082P03LogP1 * (q11EdgeS001G014082P03LogY ^ 2)) = q11EdgeS001G014082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 1 q11EdgeS001G014082P03LogP1 q11EdgeS001G014082P03LogP2 q11EdgeS001G014082P03LogP1_exact hBridge19
theorem q11EdgeS001G014082P03LogP3_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P03LogP3 := by
  have hBridge1 : q11EdgeS001G014082P03LogP3 = N3.frac (2257621602237996303385275500176227424943706299539154464054931640625) (913172898116058175163204132664918880311500269896117488156206372582609201) := rfl
  have hBridge2 : q11EdgeS001G014082P03LogP2 = N3.frac (172094675870588438627310268509635815125390625) (941243541231836574914456621205295086682722112801) := rfl
  have hBridge3 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt4 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge8 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge10 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge9.trans hBridge8
  have hInt11 : (941243541231836574914456621205295086682722112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (913172898116058175163204132664918880311500269896117488156206372582609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172094675870588438627310268509635815125390625 : Int) * (13118486035766034180625 : Int) * (913172898116058175163204132664918880311500269896117488156206372582609201 : Int) = (2257621602237996303385275500176227424943706299539154464054931640625 : Int) * 941243541231836574914456621205295086682722112801 * 970177066948006442576401 := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogP2 * (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (2257621602237996303385275500176227424943706299539154464054931640625) (913172898116058175163204132664918880311500269896117488156206372582609201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (913172898116058175163204132664918880311500269896117488156206372582609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (913172898116058175163204132664918880311500269896117488156206372582609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2257621602237996303385275500176227424943706299539154464054931640625 : Int) * 913172898116058175163204132664918880311500269896117488156206372582609201 = (2257621602237996303385275500176227424943706299539154464054931640625 : Int) * 913172898116058175163204132664918880311500269896117488156206372582609201 := rfl
  have hBridge19 : (q11EdgeS001G014082P03LogP2 * (q11EdgeS001G014082P03LogY ^ 2)) = q11EdgeS001G014082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 2 q11EdgeS001G014082P03LogP2 q11EdgeS001G014082P03LogP3 q11EdgeS001G014082P03LogP2_exact hBridge19
theorem q11EdgeS001G014082P03LogP4_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P03LogP4 := by
  have hBridge1 : q11EdgeS001G014082P03LogP4 = N3.frac (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625) (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601) := rfl
  have hBridge2 : q11EdgeS001G014082P03LogP3 = N3.frac (2257621602237996303385275500176227424943706299539154464054931640625) (913172898116058175163204132664918880311500269896117488156206372582609201) := rfl
  have hBridge3 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt4 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge8 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge10 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge9.trans hBridge8
  have hInt11 : (913172898116058175163204132664918880311500269896117488156206372582609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2257621602237996303385275500176227424943706299539154464054931640625 : Int) * (13118486035766034180625 : Int) * (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 : Int) = (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625 : Int) * 913172898116058175163204132664918880311500269896117488156206372582609201 * 970177066948006442576401 := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogP3 * (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625) (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625 : Int) * 885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 = (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625 : Int) * 885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 := rfl
  have hBridge19 : (q11EdgeS001G014082P03LogP3 * (q11EdgeS001G014082P03LogY ^ 2)) = q11EdgeS001G014082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 3 q11EdgeS001G014082P03LogP3 q11EdgeS001G014082P03LogP4 q11EdgeS001G014082P03LogP3_exact hBridge19
theorem q11EdgeS001G014082P03LogP5_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P03LogP5 := by
  have hBridge1 : q11EdgeS001G014082P03LogP5 = N3.frac (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625) (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001) := rfl
  have hBridge2 : q11EdgeS001G014082P03LogP4 = N3.frac (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625) (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601) := rfl
  have hBridge3 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt4 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge8 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge10 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge9.trans hBridge8
  have hInt11 : (885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29616577463002894566573043038194997944575405170216330514330657205396331746191558837890625 : Int) * (13118486035766034180625 : Int) * (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 : Int) = (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625 : Int) * 885939403910648038465338041936401727778228249120944519527365164872032997031275475079461368065601 * 970177066948006442576401 := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogP4 * (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625) (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625 : Int) * 859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 = (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625 : Int) * 859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 := rfl
  have hBridge19 : (q11EdgeS001G014082P03LogP4 * (q11EdgeS001G014082P03LogY ^ 2)) = q11EdgeS001G014082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 4 q11EdgeS001G014082P03LogP4 q11EdgeS001G014082P03LogP5 q11EdgeS001G014082P03LogP4_exact hBridge19
theorem q11EdgeS001G014082P03LogP6_exact : (q11EdgeS001G014082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P03LogP6 := by
  have hBridge1 : q11EdgeS001G014082P03LogP6 = N3.frac (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625) (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401) := rfl
  have hBridge2 : q11EdgeS001G014082P03LogP5 = N3.frac (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625) (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001) := rfl
  have hBridge3 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hInt4 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge8 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge10 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge9.trans hBridge8
  have hInt11 : (859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388524657875586512185954106495323097680742722559396109444285149320903374465294660367323519158596897125244140625 : Int) * (13118486035766034180625 : Int) * (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 : Int) = (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625 : Int) * 859518092379697702756547495437348884336046486354349652909973625024253752100161745869968664303994927634265438616022482001 * 970177066948006442576401 := rfl
  have hBridge15 : (q11EdgeS001G014082P03LogP5 * (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625) (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625 : Int) * 833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 = (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625 : Int) * 833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 := rfl
  have hBridge19 : (q11EdgeS001G014082P03LogP5 * (q11EdgeS001G014082P03LogY ^ 2)) = q11EdgeS001G014082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03LogY ^ 2) 5 q11EdgeS001G014082P03LogP5 q11EdgeS001G014082P03LogP6 q11EdgeS001G014082P03LogP5_exact hBridge19
def q11EdgeS001G014082P03LogPositive : QI := ⟨((633687843153 : Rat) / 549755813888), ((158421960789 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082P03LogPositive_exact : logPos q11EdgeS001G014082P03LogArgument q11EdgeS001G014082P03LogK = q11EdgeS001G014082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P03LogArgument q11EdgeS001G014082P03LogK q11EdgeS001G014082P03LogDown q11EdgeS001G014082P03LogUp q11EdgeS001G014082P03LogY q11EdgeS001G014082P03LogH0 q11EdgeS001G014082P03LogP6 q11EdgeS001G014082P03LogPositive
    q11EdgeS001G014082P03LogDown_exact q11EdgeS001G014082P03LogUp_exact q11EdgeS001G014082P03LogY_exact q11EdgeS001G014082P03LogH0_exact q11EdgeS001G014082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03LogDown = N3.frac (435219854313) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P03LogUp = N3.frac (870439708627) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P03LogY = N3.frac (-114535959575) (984975668201) := rfl
  have hBridge7 : q11EdgeS001G014082P03LogH0 = N3.frac (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724) (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099) := rfl
  have hBridge8 : q11EdgeS001G014082P03LogP6 = N3.frac (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625) (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435219854313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435219854312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984975668201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984975668200 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114535959575 : Int) * 1 < (0 : Int) * 984975668201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114535959574 rfl
  have hBridge16 : q11EdgeS001G014082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082P03LogY) = N3.frac (114535959575) (984975668201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114535959575) (984975668201))
  have hInt18 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114535959575 : Int) * (85478965193823108070199460749731678532212986375919026717548538789069016396480902495638590289735032734618259684612563178724 : Int) * (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) = (-9790415301952555545629221698618066724462441942842287397594484381845128313872348820499978191235079246753538694293636785775465564082300 : Int) * 984975668201 * 85092291145590072572898202048297539549268602149080615638087388877401121457916012841126897766095497835792278422986225718099 := rfl
  have hBridge22 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0) = N3.frac (-9790415301952555545629221698618066724462441942842287397594484381845128313872348820499978191235079246753538694293636785775465564082300) (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9790415301952555545629221698618066724462441942842287397594484381845128313872348820499978191235079246753538694293636785775465564082300 : Int) * (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) = (-19580830603905111091258443397236133448924883885684574795188968763690256627744697640999956382470158493507077388587273571550931128164600 : Int) * 1 * 83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) = N3.frac (-19580830603905111091258443397236133448924883885684574795188968763690256627744697640999956382470158493507077388587273571550931128164600) (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (821356180809947602201738236931442250486931149512726354735464326530885984222429716278480889311754768065120779614683726463758735399838791770089734593448406601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114535959575 : Int) * (5096855298891657595494129636263467781340763113849821909095405043517126449956237585832121099062778678654794168268642485141754150390625 : Int) * (821356180809947602201738236931442250486931149512726354735464326530885984222429716278480889311754768065120779614683726463758735399838791770089734593448406601 : Int) = (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * 984975668201 * 833884741853680764314218981604613846343668020840540278753886670123667220912072931404793067537371249550612410107790228207031099503491025089858401 := rfl
  have hBridge32 : ((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) = N3.frac (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375) (821356180809947602201738236931442250486931149512726354735464326530885984222429716278480889311754768065120779614683726463758735399838791770089734593448406601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984975668201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114535959575 : Int) * (-114535959575 : Int) * (970177066948006442576401 : Int) = (13118486035766034180625 : Int) * 984975668201 * 984975668201 := rfl
  have hBridge37 : (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) = N3.frac (13118486035766034180625) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082P03LogY ^ 2) = (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogY) := pow_two q11EdgeS001G014082P03LogY
  have hBridge39 : (q11EdgeS001G014082P03LogY ^ 2) = N3.frac (13118486035766034180625) (970177066948006442576401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970177066948006442576401 - (13118486035766034180625 : Int) * 1) * (970177066948006442576401 : Int) = (957058580912240408395776 : Int) * 1 * 970177066948006442576401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2)) = N3.frac (957058580912240408395776) (970177066948006442576401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (821356180809947602201738236931442250486931149512726354735464326530885984222429716278480889311754768065120779614683726463758735399838791770089734593448406601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970177066948006442576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (810250012714012936384508207427017396834558529204049631859153186140290078036659039294420674569539810220757386799689201365831769575178565598081913802484350976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957058580912240408395776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * 970177066948006442576401 * (810250012714012936384508207427017396834558529204049631859153186140290078036659039294420674569539810220757386799689201365831769575178565598081913802484350976 : Int) = (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * 821356180809947602201738236931442250486931149512726354735464326530885984222429716278480889311754768065120779614683726463758735399838791770089734593448406601 * (957058580912240408395776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))) = N3.frac (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375) (810250012714012936384508207427017396834558529204049631859153186140290078036659039294420674569539810220757386799689201365831769575178565598081913802484350976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (810250012714012936384508207427017396834558529204049631859153186140290078036659039294420674569539810220757386799689201365831769575178565598081913802484350976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * (405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 : Int) = (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * 1 * 810250012714012936384508207427017396834558529204049631859153186140290078036659039294420674569539810220757386799689201365831769575178565598081913802484350976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2)))) = N3.frac (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375) (405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G014082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G014082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((870439708627 : Int) * 549755813888 - (435219854313 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G014082P03LogUp - q11EdgeS001G014082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870439708626 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435219854313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (870439708626 : Int) = (1 : Int) * 1099511627776 * (435219854313 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082P03LogUp - q11EdgeS001G014082P03LogDown) / q11EdgeS001G014082P03LogDown) = N3.frac (1) (870439708626) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19580830603905111091258443397236133448924883885684574795188968763690256627744697640999956382470158493507077388587273571550931128164600 : Int) * 405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 - (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * 83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899) * (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) = (-3123333658495330013107785487915732273479581446340543144332242958027128345052739034119709269064373788036646192414729942574271276830098920629772445706358605975 : Int) * 83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 * 405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) = N3.frac (-3123333658495330013107785487915732273479581446340543144332242958027128345052739034119709269064373788036646192414729942574271276830098920629772445706358605975) (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3123333658495330013107785487915732273479581446340543144332242958027128345052739034119709269064373788036646192414729942574271276830098920629772445706358605975 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104) * (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 : Int) = (7348160377945967164760536804999984394968762031248411664613584190386489505146883959245199105690402665160465983468310007497190392523280004636976752943486570392424073290048893 : Int) * 13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogK : Rat) * L2.lo)) = N3.frac (7348160377945967164760536804999984394968762031248411664613584190386489505146883959245199105690402665160465983468310007497190392523280004636976752943486570392424073290048893) (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19580830603905111091258443397236133448924883885684574795188968763690256627744697640999956382470158493507077388587273571550931128164600 : Int) * 405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 + (583773212473479436662257334168881999852960583307554324801100636882528710892350888649963414938758989125577420236762983418323491513729095458984375 : Int) * 83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899) * (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) = (-3123333658456800981084535845096023289424435234350247745833944372590255703018492139200814110413476202650688099132441832838644919924489570189866325406065637225 : Int) * 83813836329881617506922489845673375892005065762619904005941575845149504876317584049126662580994127183587248813917092194503573584469899 * 405125006357006468192254103713508698417279264602024815929576593070145039018329519647210337284769905110378693399844600682915884787589282799040956901242175488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) = N3.frac (-3123333658456800981084535845096023289424435234350247745833944372590255703018492139200814110413476202650688099132441832838644919924489570189866325406065637225) (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870439708626 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3123333658456800981084535845096023289424435234350247745833944372590255703018492139200814110413476202650688099132441832838644919924489570189866325406065637225 : Int) * 870439708626 + (1 : Int) * 13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104) * (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) = (-3123333658441441933148999281266953928464688706923940478193761683012264088812982990030707377681711710996416238762454768449593668697575022157848076458804918121 : Int) * 13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 * 870439708626 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogUp - q11EdgeS001G014082P03LogDown) / q11EdgeS001G014082P03LogDown)) = N3.frac (-3123333658441441933148999281266953928464688706923940478193761683012264088812982990030707377681711710996416238762454768449593668697575022157848076458804918121) (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3123333658441441933148999281266953928464688706923940478193761683012264088812982990030707377681711710996416238762454768449593668697575022157848076458804918121 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104) * (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 : Int) = (7348160377971663003681856984495004675766520853814298276663650998361589971918538135590848569323878839198850342786599758484225477198550868225785202518688835425543610240866947 : Int) * 13369125209781213450344385422545787047770215731866818925676027571314786287604874148357941130397406868642496882194871822536224197990446332368351577740991791104 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogUp - q11EdgeS001G014082P03LogDown) / q11EdgeS001G014082P03LogDown)) + ((q11EdgeS001G014082P03LogK : Rat) * L2.hi)) = N3.frac (7348160377971663003681856984495004675766520853814298276663650998361589971918538135590848569323878839198850342786599758484225477198550868225785202518688835425543610240866947) (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267375686306 : Int) * 6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 ≤ (7348160377945967164760536804999984394968762031248411664613584190386489505146883959245199105690402665160465983468310007497190392523280004636976752943486570392424073290048893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4983890993131918832576675592905024660876056523619330388513356210840211198445484792338213495527891408440583362815716519817812824149714293634979121129287921629982125056851968 rfl
  have hInt115 : (7348160377945967164760536804999984394968762031248411664613584190386489505146883959245199105690402665160465983468310007497190392523280004636976752943486570392424073290048893 : Int) * 1099511627776 < ((1267375686306 : Int)+1) * 6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1391004679561912349113724255339540848810516377089258653042061599273116918736709988182197581207322285484557438706954141410474013423549986859878465607864078370017874943148031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogK : Rat) * L2.lo))) = N3.frac (1267375686306) 1099511627776 := root129_rdn_cert (1267375686306 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267375686312 : Int)-1) * 6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 < (7348160377971663003681856984495004675766520853814298276663650998361589971918538135590848569323878839198850342786599758484225477198550868225785202518688835425543610240866947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1362286309113409471570922977758595964526341843891157626987399857512453742488107865280861674108481358006517151375011837005438234519420419854149338450956545611320333405519871 rfl
  have hInt119 : (7348160377971663003681856984495004675766520853814298276663650998361589971918538135590848569323878839198850342786599758484225477198550868225785202518688835425543610240866947 : Int) * 1099511627776 ≤ (1267375686312 : Int) * 6374895672693831181690399848244565509686572900708589041555417810113328117182194780520411076735213693925140801522670661228286837573264280494857586737152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5012609363580421710119476870485969545160231056817431414568017952600874374694086915239549402626732335918623650147658824222848603053843860640708248286195454388679666594480128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogUp - q11EdgeS001G014082P03LogDown) / q11EdgeS001G014082P03LogDown)) + ((q11EdgeS001G014082P03LogK : Rat) * L2.hi))) = N3.frac (1267375686312) 1099511627776 := root129_rup_cert (1267375686312 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082P03LogPositive.lo = N3.frac (633687843153) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G014082P03LogPositive.hi = N3.frac (158421960789) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267375686306 : Int) * 549755813888 = (633687843153 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogK : Rat) * L2.lo))) = q11EdgeS001G014082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267375686312 : Int) * 137438953472 = (158421960789 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082P03LogY * q11EdgeS001G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P03LogY) * q11EdgeS001G014082P03LogP6) / ((1 : Rat) - (q11EdgeS001G014082P03LogY ^ 2))))) + ((q11EdgeS001G014082P03LogUp - q11EdgeS001G014082P03LogDown) / q11EdgeS001G014082P03LogDown)) + ((q11EdgeS001G014082P03LogK : Rat) * L2.hi))) = q11EdgeS001G014082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082P03LogValue : QI := ⟨((633687843153 : Rat) / 549755813888), ((158421960789 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082P03LogValue_exact : logI q11EdgeS001G014082P03LogArgument = q11EdgeS001G014082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P03LogArgument q11EdgeS001G014082P03LogK q11EdgeS001G014082P03LogPositive q11EdgeS001G014082P03LogValue q11EdgeS001G014082P03LogK_exact q11EdgeS001G014082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03LogArgument = N3.frac (31032520396469554825449654083913531681) (9799822054583724617618867896126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9799822054583724617618867896126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9799822054583724617618867896126562499 rfl
  have hInt7 : (0 : Int) * 9799822054583724617618867896126562500 < (31032520396469554825449654083913531681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31032520396469554825449654083913531680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P03LogPositive.lo = N3.frac (633687843153) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G014082P03LogPositive.hi = N3.frac (158421960789) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G014082P03LogValue.lo = N3.frac (633687843153) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G014082P03LogValue.hi = N3.frac (158421960789) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633687843153 : Int) * 549755813888 = (633687843153 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G014082P03LogPositive.lo = q11EdgeS001G014082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158421960789 : Int) * 137438953472 = (158421960789 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G014082P03LogPositive.hi = q11EdgeS001G014082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P03AtanMagnitude : Rat := ((1854212392554111653 : Rat) / 99770863125000000)
def q11EdgeS001G014082P03AtanReduced : Rat := ((99770863125000000 : Rat) / 1854212392554111653)
def q11EdgeS001G014082P03AtanRatio : Rat := ((99770863125000000 : Rat) / 1854212392554111653)
def q11EdgeS001G014082P03AtanDown : Rat := ((59162167483 : Rat) / 1099511627776)
def q11EdgeS001G014082P03AtanUp : Rat := ((14790541871 : Rat) / 274877906944)
def q11EdgeS001G014082P03AtanIndex : Nat := 0
theorem q11EdgeS001G014082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P03AtanArgument = q11EdgeS001G014082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P03AtanArgument = N3.frac (1854212392554111653) (99770863125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (99770863125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99770863124999999 rfl
  have hInt5 : (0 : Int) * 99770863125000000 ≤ (1854212392554111653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1854212392554111653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P03AtanMagnitude = N3.frac (1854212392554111653) (99770863125000000) := rfl
  have hInt8 : (99770863125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99770863125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1854212392554111653 : Int) * 99770863125000000 = (1854212392554111653 : Int) * 99770863125000000 := rfl
  have hBridge11 : q11EdgeS001G014082P03AtanArgument = q11EdgeS001G014082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P03AtanMagnitude = q11EdgeS001G014082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P03AtanMagnitude = N3.frac (1854212392554111653) (99770863125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (99770863125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99770863124999999 rfl
  have hInt5 : (1 : Int) * 99770863125000000 < (1854212392554111653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754441529429111652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (99770863125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 99770863125000000 * (1854212392554111653 : Int) = (99770863125000000 : Int) * 1 * (1854212392554111653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P03AtanMagnitude) = N3.frac (99770863125000000) (1854212392554111653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P03AtanReduced = N3.frac (99770863125000000) (1854212392554111653) := rfl
  have hInt14 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (99770863125000000 : Int) * 1854212392554111653 = (99770863125000000 : Int) * 1854212392554111653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P03AtanMagnitude) = q11EdgeS001G014082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P03AtanIndex_exact : atIdx q11EdgeS001G014082P03AtanReduced = q11EdgeS001G014082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P03AtanReduced = N3.frac (99770863125000000) (1854212392554111653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1854212392554111653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1854212392554111652 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (99770863125000000 : Int) * 8 < (1 : Int) * 1854212392554111653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056045487554111652 rfl
  have hBridge13 : q11EdgeS001G014082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P03AtanIndex]
theorem q11EdgeS001G014082P03AtanRatio_exact : (q11EdgeS001G014082P03AtanReduced - (q11EdgeS001G014082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P03AtanReduced * ((q11EdgeS001G014082P03AtanIndex : Rat) / 4)) = q11EdgeS001G014082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P03AtanReduced = N3.frac (99770863125000000) (1854212392554111653) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((99770863125000000 : Int) * 1 - (0 : Int) * 1854212392554111653) * (1854212392554111653 : Int) = (99770863125000000 : Int) * 1854212392554111653 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P03AtanReduced - ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (99770863125000000) (1854212392554111653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99770863125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1854212392554111653 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P03AtanReduced * ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P03AtanReduced * ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (99770863125000000 : Int) * 1 * (1854212392554111653 : Int) = (99770863125000000 : Int) * 1854212392554111653 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P03AtanReduced - ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P03AtanReduced * ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (99770863125000000) (1854212392554111653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P03AtanRatio = N3.frac (99770863125000000) (1854212392554111653) := rfl
  have hInt35 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1854212392554111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (99770863125000000 : Int) * 1854212392554111653 = (99770863125000000 : Int) * 1854212392554111653 := rfl
  have hBridge38 : ((q11EdgeS001G014082P03AtanReduced - ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P03AtanReduced * ((q11EdgeS001G014082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P03AtanDown_exact : rdn q11EdgeS001G014082P03AtanRatio = q11EdgeS001G014082P03AtanDown := by
  have hBridge1 : q11EdgeS001G014082P03AtanRatio = N3.frac (99770863125000000) (1854212392554111653) := rfl
  have hInt2 : 0 < (1854212392554111653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59162167483 : Int) * 1854212392554111653 ≤ (99770863125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1844748404932020601 rfl
  have hInt4 : (99770863125000000 : Int) * 1099511627776 < ((59162167483 : Int)+1) * 1854212392554111653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9463987622091051 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P03AtanRatio) = N3.frac (59162167483) 1099511627776 := root129_rdn_cert (59162167483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59162167483 : Int) * 1099511627776 = (59162167483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P03AtanRatio) = q11EdgeS001G014082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P03AtanUp_exact : rup q11EdgeS001G014082P03AtanRatio = q11EdgeS001G014082P03AtanUp := by
  have hBridge1 : q11EdgeS001G014082P03AtanRatio = N3.frac (99770863125000000) (1854212392554111653) := rfl
  have hInt2 : 0 < (1854212392554111653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59162167484 : Int)-1) * 1854212392554111653 < (99770863125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1844748404932020600 rfl
  have hInt4 : (99770863125000000 : Int) * 1099511627776 ≤ (59162167484 : Int) * 1854212392554111653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9463987622091052 rfl
  have hBridge5 : (rup q11EdgeS001G014082P03AtanRatio) = N3.frac (59162167484) 1099511627776 := root129_rup_cert (59162167484 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P03AtanUp = N3.frac (14790541871) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59162167484 : Int) * 274877906944 = (14790541871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P03AtanRatio) = q11EdgeS001G014082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P03AtanH0 : Rat := ((8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G014082P03AtanH1 : Rat := ((2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G014082P03AtanH2 : Rat := ((1221898535679503345628667978478686463161314494205012140514206294806516456813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G014082P03AtanH3 : Rat := ((144363613322998256411051608826720354276049147891919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G014082P03AtanH4 : Rat := ((13266682557209342038770335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G014082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P03AtanP1 : Rat := ((3500162061286542555289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G014082P03AtanP2 : Rat := ((12251134455269658482851212017249549621873521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G014082P03AtanP3 : Rat := ((42880956028055231518104710423870692433631984238922823434907602569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G014082P03AtanP4 : Rat := ((150090295441095391685755736063445640817121734181278332900725613272380931310734120937441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G014082P03AtanP5 : Rat := ((525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G014082P03AtanP6 : Rat := ((1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G014082P03AtanH6_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 6 0 = q11EdgeS001G014082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P03AtanH5_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 5 1 = q11EdgeS001G014082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3500162061286542555289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH6)) = q11EdgeS001G014082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P03AtanDown ^ 2) 5 0 q11EdgeS001G014082P03AtanH6 q11EdgeS001G014082P03AtanH5 q11EdgeS001G014082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f83bab4672ba3095 : q11EdgeS001G014082P03AtanH4 = N3.frac (13266682557209342038770335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanH4_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 4 2 = q11EdgeS001G014082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH4 = N3.frac (13266682557209342038770335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f83bab4672ba3095
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3500162061286542555289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3500162061286542555289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH5) = N3.frac (-3500162061286542555289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3500162061286542555289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266682557209342038770335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH5)) = N3.frac (13266682557209342038770335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266682557209342038770335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266682557209342038770335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH5)) = q11EdgeS001G014082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P03AtanDown ^ 2) 4 1 q11EdgeS001G014082P03AtanH5 q11EdgeS001G014082P03AtanH4 q11EdgeS001G014082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10104c243d96e849 : q11EdgeS001G014082P03AtanH3 = N3.frac (144363613322998256411051608826720354276049147891919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanH3_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 3 3 = q11EdgeS001G014082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH3 = N3.frac (144363613322998256411051608826720354276049147891919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10104c243d96e849
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P03AtanH4 = N3.frac (13266682557209342038770335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f83bab4672ba3095
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3500162061286542555289 : Int) * (13266682557209342038770335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46435538965876070159027087455952095698310551815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH4) = N3.frac (-46435538965876070159027087455952095698310551815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46435538965876070159027087455952095698310551815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144363613322998256411051608826720354276049147891919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH4)) = N3.frac (144363613322998256411051608826720354276049147891919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144363613322998256411051608826720354276049147891919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144363613322998256411051608826720354276049147891919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH4)) = q11EdgeS001G014082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P03AtanDown ^ 2) 3 2 q11EdgeS001G014082P03AtanH4 q11EdgeS001G014082P03AtanH3 q11EdgeS001G014082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d88cc64796f18fda : q11EdgeS001G014082P03AtanH2 = N3.frac (1221898535679503345628667978478686463161314494205012140514206294806516456813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanH2_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 2 4 = q11EdgeS001G014082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH2 = N3.frac (1221898535679503345628667978478686463161314494205012140514206294806516456813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d88cc64796f18fda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P03AtanH3 = N3.frac (144363613322998256411051608826720354276049147891919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10104c243d96e849
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3500162061286542555289 : Int) * (144363613322998256411051608826720354276049147891919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-505296042383398954511437907231213661426369265958359492813360537853809591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH3) = N3.frac (-505296042383398954511437907231213661426369265958359492813360537853809591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-505296042383398954511437907231213661426369265958359492813360537853809591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221898535679503345628667978478686463161314494205012140514206294806516456813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH3)) = N3.frac (1221898535679503345628667978478686463161314494205012140514206294806516456813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221898535679503345628667978478686463161314494205012140514206294806516456813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221898535679503345628667978478686463161314494205012140514206294806516456813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH3)) = q11EdgeS001G014082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P03AtanDown ^ 2) 2 3 q11EdgeS001G014082P03AtanH3 q11EdgeS001G014082P03AtanH2 q11EdgeS001G014082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f0006500be61c9c : q11EdgeS001G014082P03AtanH1 = N3.frac (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanH1_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 1 5 = q11EdgeS001G014082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH1 = N3.frac (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f0006500be61c9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P03AtanH2 = N3.frac (1221898535679503345628667978478686463161314494205012140514206294806516456813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d88cc64796f18fda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3500162061286542555289 : Int) * (1221898535679503345628667978478686463161314494205012140514206294806516456813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4276842897326978394409526078835525926158159993484284670453882665983358431828555646976827433233957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH2) = N3.frac (-4276842897326978394409526078835525926158159993484284670453882665983358431828555646976827433233957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4276842897326978394409526078835525926158159993484284670453882665983358431828555646976827433233957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH2)) = N3.frac (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH2)) = q11EdgeS001G014082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P03AtanDown ^ 2) 1 4 q11EdgeS001G014082P03AtanH2 q11EdgeS001G014082P03AtanH1 q11EdgeS001G014082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3fabe7581ad489b : q11EdgeS001G014082P03AtanH0 = N3.frac (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanH0_exact : hsum (-q11EdgeS001G014082P03AtanDown ^ 2) 0 6 = q11EdgeS001G014082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge8 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (-3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P03AtanH0 = N3.frac (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3fabe7581ad489b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P03AtanH1 = N3.frac (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f0006500be61c9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3500162061286542555289 : Int) * (2462788183591324166771840544546997166439965563328449664618379174368680424844811279629544382978511323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8620157765191149196549046004802921889331819701932282565774723148328324271332274035970259729355059071821016174269640037347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH1) = N3.frac (-8620157765191149196549046004802921889331819701932282565774723148328324271332274035970259729355059071821016174269640037347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8620157765191149196549046004802921889331819701932282565774723148328324271332274035970259729355059071821016174269640037347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH1)) = N3.frac (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P03AtanDown ^ 2)) * q11EdgeS001G014082P03AtanH1)) = q11EdgeS001G014082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P03AtanDown ^ 2) 0 5 q11EdgeS001G014082P03AtanH1 q11EdgeS001G014082P03AtanH0 q11EdgeS001G014082P03AtanH1_exact hBridge33
theorem q11EdgeS001G014082P03AtanP0_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5415eb220c2ea85b : q11EdgeS001G014082P03AtanP1 = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanP1_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP1 = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5415eb220c2ea85b
  have hBridge2 : q11EdgeS001G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge10 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3500162061286542555289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03AtanP0 * (q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3500162061286542555289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3500162061286542555289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P03AtanP0 * (q11EdgeS001G014082P03AtanDown ^ 2)) = q11EdgeS001G014082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03AtanDown ^ 2) 0 q11EdgeS001G014082P03AtanP0 q11EdgeS001G014082P03AtanP1 q11EdgeS001G014082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f50a9be19b1ddb5 : q11EdgeS001G014082P03AtanP2 = N3.frac (12251134455269658482851212017249549621873521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanP2_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP2 = N3.frac (12251134455269658482851212017249549621873521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f50a9be19b1ddb5
  have hBridge2 : q11EdgeS001G014082P03AtanP1 = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5415eb220c2ea85b
  have hBridge3 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge10 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3500162061286542555289 : Int) * (3500162061286542555289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12251134455269658482851212017249549621873521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03AtanP1 * (q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (12251134455269658482851212017249549621873521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12251134455269658482851212017249549621873521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12251134455269658482851212017249549621873521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P03AtanP1 * (q11EdgeS001G014082P03AtanDown ^ 2)) = q11EdgeS001G014082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03AtanDown ^ 2) 1 q11EdgeS001G014082P03AtanP1 q11EdgeS001G014082P03AtanP2 q11EdgeS001G014082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a9f7fefc7560505d : q11EdgeS001G014082P03AtanP3 = N3.frac (42880956028055231518104710423870692433631984238922823434907602569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanP3_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP3 = N3.frac (42880956028055231518104710423870692433631984238922823434907602569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9f7fefc7560505d
  have hBridge2 : q11EdgeS001G014082P03AtanP2 = N3.frac (12251134455269658482851212017249549621873521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f50a9be19b1ddb5
  have hBridge3 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge10 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12251134455269658482851212017249549621873521 : Int) * (3500162061286542555289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (42880956028055231518104710423870692433631984238922823434907602569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03AtanP2 * (q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (42880956028055231518104710423870692433631984238922823434907602569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42880956028055231518104710423870692433631984238922823434907602569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (42880956028055231518104710423870692433631984238922823434907602569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P03AtanP2 * (q11EdgeS001G014082P03AtanDown ^ 2)) = q11EdgeS001G014082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03AtanDown ^ 2) 2 q11EdgeS001G014082P03AtanP2 q11EdgeS001G014082P03AtanP3 q11EdgeS001G014082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ead361ab3f029e27 : q11EdgeS001G014082P03AtanP4 = N3.frac (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanP4_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP4 = N3.frac (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ead361ab3f029e27
  have hBridge2 : q11EdgeS001G014082P03AtanP3 = N3.frac (42880956028055231518104710423870692433631984238922823434907602569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9f7fefc7560505d
  have hBridge3 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge10 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42880956028055231518104710423870692433631984238922823434907602569 : Int) * (3500162061286542555289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03AtanP3 * (q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P03AtanP3 * (q11EdgeS001G014082P03AtanDown ^ 2)) = q11EdgeS001G014082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03AtanDown ^ 2) 3 q11EdgeS001G014082P03AtanP3 q11EdgeS001G014082P03AtanP4 q11EdgeS001G014082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56dceff36cbe10ed : q11EdgeS001G014082P03AtanP5 = N3.frac (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanP5_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP5 = N3.frac (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56dceff36cbe10ed
  have hBridge2 : q11EdgeS001G014082P03AtanP4 = N3.frac (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ead361ab3f029e27
  have hBridge3 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge10 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150090295441095391685755736063445640817121734181278332900725613272380931310734120937441 : Int) * (3500162061286542555289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03AtanP4 * (q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P03AtanP4 * (q11EdgeS001G014082P03AtanDown ^ 2)) = q11EdgeS001G014082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03AtanDown ^ 2) 4 q11EdgeS001G014082P03AtanP4 q11EdgeS001G014082P03AtanP5 q11EdgeS001G014082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6fa803408f35568b : q11EdgeS001G014082P03AtanP6 = N3.frac (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanP6_exact : (q11EdgeS001G014082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P03AtanP6 = N3.frac (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6fa803408f35568b
  have hBridge2 : q11EdgeS001G014082P03AtanP5 = N3.frac (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56dceff36cbe10ed
  have hBridge3 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59162167483 : Int) * (59162167483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3500162061286542555289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P03AtanDown ^ 2) = (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanDown) := pow_two q11EdgeS001G014082P03AtanDown
  have hBridge10 : (q11EdgeS001G014082P03AtanDown ^ 2) = N3.frac (3500162061286542555289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (525340357870210607040189482397240694838631296945523456954930378800849711702998217390192085713796500252675449 : Int) * (3500162061286542555289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P03AtanP5 * (q11EdgeS001G014082P03AtanDown ^ 2)) = N3.frac (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P03AtanP5 * (q11EdgeS001G014082P03AtanDown ^ 2)) = q11EdgeS001G014082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P03AtanDown ^ 2) 5 q11EdgeS001G014082P03AtanP5 q11EdgeS001G014082P03AtanP6 q11EdgeS001G014082P03AtanP5_exact hBridge19
def q11EdgeS001G014082P03AtanSeries : QI := ⟨((8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Rat) / (45045 * 2 ^ 520)), ((8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082P03AtanShifted : QI := ⟨((8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Rat) / (45045 * 2 ^ 520)), ((8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082P03AtanPositive : QI := ⟨((4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G014082P03AtanValue : QI := ⟨((834001828227 : Rat) / 549755813888), ((208500457057 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_26497a62d9b06a5b : q11EdgeS001G014082P03AtanSeries.lo = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84e584ef895bfbae : q11EdgeS001G014082P03AtanSeries.hi = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanSeries_exact : atser q11EdgeS001G014082P03AtanRatio = q11EdgeS001G014082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P03AtanRatio q11EdgeS001G014082P03AtanDown q11EdgeS001G014082P03AtanUp q11EdgeS001G014082P03AtanH0 q11EdgeS001G014082P03AtanP6 q11EdgeS001G014082P03AtanSeries
    q11EdgeS001G014082P03AtanDown_exact q11EdgeS001G014082P03AtanUp_exact q11EdgeS001G014082P03AtanH0_exact q11EdgeS001G014082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03AtanDown = N3.frac (59162167483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P03AtanUp = N3.frac (14790541871) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G014082P03AtanH0 = N3.frac (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3fabe7581ad489b
  have hBridge7 : q11EdgeS001G014082P03AtanP6 = N3.frac (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6fa803408f35568b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59162167483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59162167483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59162167483 : Int) * (8938875669805947113961210884985633222663098752451327189392459947265015686017022465355750889386322526853583474711300424510493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (528843259486773249265613645943002682768003279676293775984468376417462205802761224284350499295099820423167470549591050787618785156899119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanH0) = N3.frac (528843259486773249265613645943002682768003279676293775984468376417462205802761224284350499295099820423167470549591050787618785156899119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59162167483 : Int) * (1838776389880006297382418597691936958564303416797785673157312330760647385114310252495616848971488171465967281039687346315255399761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) = N3.frac (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) / (13 : Rat)) = N3.frac (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((528843259486773249265613645943002682768003279676293775984468376417462205802761224284350499295099820423167470549591050787618785156899119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanH0) - ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) / (13 : Rat))) = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((528843259486773249265613645943002682768003279676293775984468376417462205802761224284350499295099820423167470549591050787618785156899119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (108785996741867038838833353576264371581258949969819751538870809518602513383638824258169702742247899492022977915468113152658962878580400171563 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8311319521995352137062513150064930171628254552511651908278815061810185753349320227718633460471730589521802273535097503081320139330457628125457406091415871832067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanH0) + ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) / (13 : Rat))) = N3.frac (8311319521995352137062513150064930171628254552511651908278815061810185753349320227718633460471730589521802273535097503081320139330457628125457406091415871832067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14790541871 : Int) * 1099511627776 - (59162167483 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G014082P03AtanUp - q11EdgeS001G014082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8311319521995352137062513150064930171628254552511651908278815061810185753349320227718633460471730589521802273535097503081320139330457628125457406091415871832067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanH0) + ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P03AtanUp - q11EdgeS001G014082P03AtanDown)) = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P03AtanSeries.lo = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26497a62d9b06a5b
  have hBridge52 : q11EdgeS001G014082P03AtanSeries.hi = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84e584ef895bfbae
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanH0) - ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) / (13 : Rat))) = q11EdgeS001G014082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanH0) + ((q11EdgeS001G014082P03AtanDown * q11EdgeS001G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P03AtanUp - q11EdgeS001G014082P03AtanDown)) = q11EdgeS001G014082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b6ce3c08b71dc078 : q11EdgeS001G014082P03AtanShifted.lo = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f661220b11b72e3 : q11EdgeS001G014082P03AtanShifted.hi = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanShifted_exact : atanS q11EdgeS001G014082P03AtanReduced = q11EdgeS001G014082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P03AtanReduced q11EdgeS001G014082P03AtanRatio q11EdgeS001G014082P03AtanIndex q11EdgeS001G014082P03AtanSeries q11EdgeS001G014082P03AtanShifted
    q11EdgeS001G014082P03AtanIndex_exact q11EdgeS001G014082P03AtanRatio_exact q11EdgeS001G014082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03AtanSeries.lo = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26497a62d9b06a5b
  have hBridge5 : q11EdgeS001G014082P03AtanSeries.hi = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84e584ef895bfbae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P03AtanSeries.lo) = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P03AtanSeries.hi) = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P03AtanShifted.lo = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ce3c08b71dc078
  have hBridge17 : q11EdgeS001G014082P03AtanShifted.hi = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f661220b11b72e3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P03AtanSeries.lo) = q11EdgeS001G014082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P03AtanSeries.hi) = q11EdgeS001G014082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f9846e1f13f8eb4 : q11EdgeS001G014082P03AtanPositive.lo = N3.frac (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f4f120bb2a658cb : q11EdgeS001G014082P03AtanPositive.hi = N3.frac (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P03AtanPositive_exact : atanP q11EdgeS001G014082P03AtanMagnitude = q11EdgeS001G014082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P03AtanMagnitude q11EdgeS001G014082P03AtanReduced q11EdgeS001G014082P03AtanShifted q11EdgeS001G014082P03AtanPositive
    q11EdgeS001G014082P03AtanReduced_exact q11EdgeS001G014082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03AtanMagnitude = N3.frac (1854212392554111653) (99770863125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99770863125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99770863124999999 rfl
  have hInt7 : (1 : Int) * 99770863125000000 < (1854212392554111653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754441529429111652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P03AtanShifted.lo = N3.frac (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ce3c08b71dc078
  have hBridge24 : q11EdgeS001G014082P03AtanShifted.hi = N3.frac (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f661220b11b72e3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8311319522135971300511497020127514218844287728754097511615158687300636478595645097693769802830049777934297269375991907193683900658783082189930946903037712809987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P03AtanShifted.hi) = N3.frac (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8311319521995351383175555728926351018513114268999556850154291770959307588974610263803215711854678480405762269757154023362083185136433480198844657529242682900477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P03AtanShifted.lo) = N3.frac (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P03AtanPositive.lo = N3.frac (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f9846e1f13f8eb4
  have hBridge46 : q11EdgeS001G014082P03AtanPositive.hi = N3.frac (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f4f120bb2a658cb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P03AtanShifted.hi) = q11EdgeS001G014082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P03AtanShifted.lo) = q11EdgeS001G014082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P03AtanValue_exact : atanI q11EdgeS001G014082P03AtanArgument = q11EdgeS001G014082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P03AtanArgument q11EdgeS001G014082P03AtanMagnitude q11EdgeS001G014082P03AtanPositive q11EdgeS001G014082P03AtanValue
    q11EdgeS001G014082P03AtanMagnitude_exact q11EdgeS001G014082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03AtanArgument = N3.frac (1854212392554111653) (99770863125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99770863125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99770863124999999 rfl
  have hInt7 : (0 : Int) * 99770863125000000 ≤ (1854212392554111653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1854212392554111653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P03AtanPositive.lo = N3.frac (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f9846e1f13f8eb4
  have hBridge10 : q11EdgeS001G014082P03AtanPositive.hi = N3.frac (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f4f120bb2a658cb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1668003656454 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1640057435094608556384564367692365751511349869006027773318531708031451420320929030385074610136691915494690473438605573956837577318956941955881121010342836160112748749737951232 rfl
  have hInt13 : (4473748756417960529097020311340300870988618501553740324249691652725792418900835649550694391237707538924992353927598116990076469376378199282571058295430063703384426725970218057 : Int) * 1099511627776 < ((1668003656454 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1308940163559025654310318230179618324720622950274169295526965485486355516860042276109263416039715139682543340291913294015366249103231208645862549494926002239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P03AtanPositive.lo) = N3.frac (1668003656454) 1099511627776 := root129_rdn_cert (1668003656454 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1668003656456 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1640073261462299602956562333925649076288125848988470993376326928820851704236408559570328946987602191967888810065632737134854773710868038240046654512272238265878453218101428223 rfl
  have hInt17 : (4473748756420642641182534443223972087702706421999966330855614756040739868967144030634909289780411927346970097975770608729425481682380296223885597046029221427018259519414530999 : Int) * 1099511627776 ≤ (1668003656456 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1308924337191334607738320263946334999943846970291726075469170264696955232944562746924009079188804863209345003664886130837349052711320112361697015992996600134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G014082P03AtanPositive.hi) = N3.frac (1668003656456) 1099511627776 := root129_rup_cert (1668003656456 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P03AtanValue.lo = N3.frac (834001828227) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082P03AtanValue.hi = N3.frac (208500457057) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668003656454 : Int) * 549755813888 = (834001828227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P03AtanPositive.lo) = q11EdgeS001G014082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668003656456 : Int) * 137438953472 = (208500457057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P03AtanPositive.hi) = q11EdgeS001G014082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P03 : EV := ⟨⟨((-167064081661 : Rat) / 274877906944), ((-668256326637 : Rat) / 1099511627776)⟩, ⟨((633687843153 : Rat) / 1099511627776), ((158421960789 : Rat) / 274877906944)⟩, ⟨((834001828227 : Rat) / 549755813888), ((208500457057 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G014082P03AtU_exact : edge q11EdgeS001G014082P03U q11EdgeS001G014082Y = q11EdgeS001G014082P03 := by
  refine q11Edge082_exact q11EdgeS001G014082P03U q11EdgeS001G014082Y q11EdgeS001G014082P03LogArgument q11EdgeS001G014082P03AtanArgument q11EdgeS001G014082P03LogValue q11EdgeS001G014082P03AtanValue q11EdgeS001G014082P03
    q11EdgeS001G014082P03LogArgument_exact q11EdgeS001G014082P03AtanArgument_exact q11EdgeS001G014082P03LogValue_exact q11EdgeS001G014082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P03U = N3.frac (5562637177662334959) (3130466747081611250) := rfl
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
  have hInt17 : 0 < (3130466747081611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130466747081611249 rfl
  have hInt18 : (0 : Int) * 3130466747081611250 ≤ (5562637177662334959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5562637177662334959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P03LogValue.lo = N3.frac (633687843153) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G014082P03LogValue.hi = N3.frac (158421960789) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633687843153 : Int) * (1099511627776 : Int) = (633687843153 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) = N3.frac (633687843153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158421960789 : Int) * (274877906944 : Int) = (158421960789 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) = N3.frac (158421960789) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P03AtanValue.lo = N3.frac (834001828227) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082P03AtanValue.hi = N3.frac (208500457057) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633687843153 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465823784623 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465823784623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5562637177662334959 : Int) * (-465823784623 : Int) * (3441984588782342083004334080000 : Int) = (-2591208702583272106560499535457 : Int) * 3130466747081611250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2591208702583272106560499535457) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (834001828227 : Int) * (43024807359779276037554176 : Int) = (6240681168752683382203125 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.lo) = N3.frac (6240681168752683382203125) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2591208702583272106560499535457 : Int) * 43024807359779276037554176 + (6240681168752683382203125 : Int) * 3441984588782342083004334080000) * (3441984588782342083004334080000 : Int) = (-2091954209083057435984249535457 : Int) * 3441984588782342083004334080000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.lo)) = N3.frac (-2091954209083057435984249535457) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158421960789 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116455946155 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116455946155) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3130466747081611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172099229439117104150216704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5562637177662334959 : Int) * (-116455946155 : Int) * (172099229439117104150216704000 : Int) = (-129560435128329209751375626529 : Int) * 3130466747081611250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) - (1 : Rat))) = N3.frac (-129560435128329209751375626529) (172099229439117104150216704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (208500457057 : Int) * (10756201839944819009388544 : Int) = (1560170292190041549234375 : Int) * 2504373397665289 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.hi) = N3.frac (1560170292190041549234375) (10756201839944819009388544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172099229439117104150216704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172099229439117104150216704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129560435128329209751375626529 : Int) * 10756201839944819009388544 + (1560170292190041549234375 : Int) * 172099229439117104150216704000) * (172099229439117104150216704000 : Int) = (-104597710453288544963625626529 : Int) * 172099229439117104150216704000 * 10756201839944819009388544 := rfl
  have hBridge77 : ((q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.hi)) = N3.frac (-104597710453288544963625626529) (172099229439117104150216704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3441984588782342083004334080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-668256326644 : Int) * 3441984588782342083004334080000 ≤ (-2091954209083057435984249535457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3179683417548512404083329466368 rfl
  have hInt80 : (-2091954209083057435984249535457 : Int) * 1099511627776 < ((-668256326644 : Int)+1) * 3441984588782342083004334080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262301171233829678921004613631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.lo))) = N3.frac (-668256326644) 1099511627776 := root129_rdn_cert (-668256326644 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172099229439117104150216704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-668256326637 : Int)-1) * 172099229439117104150216704000 < (-104597710453288544963625626529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76726200169299831139122282495 rfl
  have hInt84 : (-104597710453288544963625626529 : Int) * 1099511627776 ≤ (-668256326637 : Int) * 172099229439117104150216704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95373029269817273011094421504 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.hi))) = N3.frac (-668256326637) 1099511627776 := root129_rup_cert (-668256326637 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P03.g.lo = N3.frac (-167064081661) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-668256326644 : Int) * 274877906944 = (-167064081661 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.lo))) = q11EdgeS001G014082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P03.g.hi = N3.frac (-668256326637) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-668256326637 : Int) * 1099511627776 = (-668256326637 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P03AtanValue.hi))) = q11EdgeS001G014082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P03.l.lo = N3.frac (633687843153) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633687843153 : Int) * 1099511627776 = (633687843153 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.lo) = q11EdgeS001G014082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P03.l.hi = N3.frac (158421960789) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158421960789 : Int) * 274877906944 = (158421960789 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P03LogValue.hi) = q11EdgeS001G014082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P03.a.lo = N3.frac (834001828227) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (834001828227 : Int) * 549755813888 = (834001828227 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082P03AtanValue.lo = q11EdgeS001G014082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P03.a.hi = N3.frac (208500457057) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208500457057 : Int) * 137438953472 = (208500457057 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G014082P03AtanValue.hi = q11EdgeS001G014082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P03_exact : edge (q11EdgeS001G014082X - pinnedEdge 3) q11EdgeS001G014082Y = q11EdgeS001G014082P03 := by
  rw [q11EdgeS001G014082P03U_exact]
  exact q11EdgeS001G014082P03AtU_exact

end Li2Lean.P0.Q11Data
end
