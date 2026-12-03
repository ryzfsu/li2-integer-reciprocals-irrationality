/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082E0U : Rat := ((480856967437222473289 : Rat) / 202816461802779805000)
def q11EdgeS003G014082E0LogArgument : Rat := ((234177384600913549091237600074950318477521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082E0AtanArgument : Rat := ((480856967437222473289 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082E0U_exact : q11EdgeS003G014082X = q11EdgeS003G014082E0U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082E0U = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480856967437222473289 : Int) * 202816461802779805000 = (480856967437222473289 : Int) * 202816461802779805000 := rfl
  have hBridge6 : q11EdgeS003G014082X = q11EdgeS003G014082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G014082E0LogArgument_exact : q11EdgeS003G014082E0U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082E0LogArgument := by
  have hBridge1 : q11EdgeS003G014082E0U = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480856967437222473289 : Int) * (480856967437222473289 : Int) * (41134517178198439669195625315838025000000 : Int) = (231223423132922034011137600074950318477521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082E0U * q11EdgeS003G014082E0U) = N3.frac (231223423132922034011137600074950318477521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0U ^ 2) = (q11EdgeS003G014082E0U * q11EdgeS003G014082E0U) := pow_two q11EdgeS003G014082E0U
  have hBridge8 : (q11EdgeS003G014082E0U ^ 2) = N3.frac (231223423132922034011137600074950318477521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231223423132922034011137600074950318477521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (234177384600913549091237600074950318477521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082E0U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (234177384600913549091237600074950318477521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082E0LogArgument = N3.frac (234177384600913549091237600074950318477521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234177384600913549091237600074950318477521 : Int) * 41134517178198439669195625315838025000000 = (234177384600913549091237600074950318477521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082E0U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082E0AtanArgument_exact : q11EdgeS003G014082E0U / q11EdgeS003G014082Y = q11EdgeS003G014082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G014082E0U = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (480856967437222473289 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (480856967437222473289 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082E0U / q11EdgeS003G014082Y) = N3.frac (480856967437222473289) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082E0AtanArgument = N3.frac (480856967437222473289) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (480856967437222473289 : Int) * 54350358490000000000 = (480856967437222473289 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082E0U / q11EdgeS003G014082Y) = q11EdgeS003G014082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082E0LogK : Int := 3
def q11EdgeS003G014082E0LogDown : Rat := ((782435211939 : Rat) / 1099511627776)
def q11EdgeS003G014082E0LogUp : Rat := ((195608802985 : Rat) / 274877906944)
def q11EdgeS003G014082E0LogY : Rat := ((-317076415837 : Rat) / 1881946839715)
theorem q11EdgeS003G014082E0LogK_exact : logRed q11EdgeS003G014082E0LogArgument = q11EdgeS003G014082E0LogK := by
  have hBridge1 : q11EdgeS003G014082E0LogArgument = N3.frac (234177384600913549091237600074950318477521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8526432844464022731537956627029160175119 : Int) * 234177384600913549091237600074950318477521 + (48540687492259553587377053685270673727993 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082E0LogArgument.num = (234177384600913549091237600074950318477521 : Int) ∧ q11EdgeS003G014082E0LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (-8526432844464022731537956627029160175119) (48540687492259553587377053685270673727993) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 234177384600913549091237600074950318477521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (234177384600913549091237600074950318477521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 234177384600913549091237600074950318477521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (329076137425587517353565002526704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234177384600913549091237600074950318477521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (234177384600913549091237600074950318477521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082E0LogArgument / pow2z (3 : Int)) = N3.frac (234177384600913549091237600074950318477521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (329076137425587517353565002526704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329076137425587517353565002526704199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (234177384600913549091237600074950318477521 : Int) * 3 ≤ (4 : Int) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613772395899609422140547209881965844567437 rfl
  have hBridge42 : (q11EdgeS003G014082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (329076137425587517353565002526704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329076137425587517353565002526704199999999 rfl
  have hInt45 : (2 : Int) * 329076137425587517353565002526704200000000 ≤ (234177384600913549091237600074950318477521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44379878951565612566582795171442555432563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G014082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 234177384600913549091237600074950318477521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G014082E0LogDown_exact : rdn (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK) = q11EdgeS003G014082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogArgument = N3.frac (234177384600913549091237600074950318477521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329076137425587517353565002526704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234177384600913549091237600074950318477521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (234177384600913549091237600074950318477521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK) = N3.frac (234177384600913549091237600074950318477521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (329076137425587517353565002526704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (782435211939 : Int) * 329076137425587517353565002526704200000000 ≤ (234177384600913549091237600074950318477521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219793515830466047589453037387280975223296 rfl
  have hInt18 : (234177384600913549091237600074950318477521 : Int) * 1099511627776 < ((782435211939 : Int)+1) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109282621595121469764111965139423224776703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK)) = N3.frac (782435211939) 1099511627776 := root129_rdn_cert (782435211939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082E0LogDown = N3.frac (782435211939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782435211939 : Int) * 1099511627776 = (782435211939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK)) = q11EdgeS003G014082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082E0LogUp_exact : rup (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK) = q11EdgeS003G014082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogArgument = N3.frac (234177384600913549091237600074950318477521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329076137425587517353565002526704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234177384600913549091237600074950318477521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (234177384600913549091237600074950318477521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK) = N3.frac (234177384600913549091237600074950318477521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (329076137425587517353565002526704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((782435211940 : Int)-1) * 329076137425587517353565002526704200000000 < (234177384600913549091237600074950318477521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219793515830466047589453037387280975223295 rfl
  have hInt18 : (234177384600913549091237600074950318477521 : Int) * 1099511627776 ≤ (782435211940 : Int) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109282621595121469764111965139423224776704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK)) = N3.frac (782435211940) 1099511627776 := root129_rup_cert (782435211940 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082E0LogUp = N3.frac (195608802985) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782435211940 : Int) * 274877906944 = (195608802985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082E0LogArgument / pow2z q11EdgeS003G014082E0LogK)) = q11EdgeS003G014082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082E0LogY_exact : logCoordinate q11EdgeS003G014082E0LogDown = q11EdgeS003G014082E0LogY := by
  have hBridge1 : q11EdgeS003G014082E0LogDown = N3.frac (782435211939) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((782435211939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-317076415837 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082E0LogDown - (1 : Rat)) = N3.frac (-317076415837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((782435211939 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1881946839715 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082E0LogDown + (1 : Rat)) = N3.frac (1881946839715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-317076415837 : Int) * 1099511627776 * (1881946839715 : Int) = (-317076415837 : Int) * 1099511627776 * (1881946839715 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082E0LogDown - (1 : Rat)) / (q11EdgeS003G014082E0LogDown + (1 : Rat))) = N3.frac (-317076415837) (1881946839715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082E0LogDown = ((q11EdgeS003G014082E0LogDown - (1 : Rat)) / (q11EdgeS003G014082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082E0LogDown = N3.frac (-317076415837) (1881946839715) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt23 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-317076415837 : Int) * 1881946839715 = (-317076415837 : Int) * 1881946839715 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082E0LogDown = q11EdgeS003G014082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082E0LogH0 : Rat := ((389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812 : Rat) / 386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125)
def q11EdgeS003G014082E0LogH1 : Rat := ((36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423 : Rat) / 109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125)
def q11EdgeS003G014082E0LogH2 : Rat := ((6285213058379965486802296928216077029529735078194151841135965378502143239392 : Rat) / 30787706928427125024571411691477060483597845928495187904140819589339618078125)
def q11EdgeS003G014082E0LogH3 : Rat := ((1269891650079339592792875050944776168711496771059743 : Rat) / 8692859108276417643149767847195445255296400487933125)
def q11EdgeS003G014082E0LogH4 : Rat := ((39863800063966378213788596 : Rat) / 350630666843814314226841275)
def q11EdgeS003G014082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082E0LogP1 : Rat := ((100537453480038144410569 : Rat) / 3541723907513275901281225)
def q11EdgeS003G014082E0LogP2 : Rat := ((10107779552250833994206207170656297656438903761 : Rat) / 12543808237051107710172825176328203831596537500625)
def q11EdgeS003G014082E0LogP3 : Rat := ((1016210416520899007276891141747047610436825095000727216331523862250009 : Rat) / 44426705524425865836322383393184791462623154297972854118529321196738265625)
def q11EdgeS003G014082E0LogP4 : Rat := ((102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121 : Rat) / 157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625)
def q11EdgeS003G014082E0LogP5 : Rat := ((10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849 : Rat) / 557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625)
def q11EdgeS003G014082E0LogP6 : Rat := ((1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081 : Rat) / 1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625)
theorem q11EdgeS003G014082E0LogH6_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 6 0 = q11EdgeS003G014082E0LogH6 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082E0LogH5_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 5 1 = q11EdgeS003G014082E0LogH5 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100537453480038144410569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3541723907513275901281225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH6)) = q11EdgeS003G014082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 5 0 q11EdgeS003G014082E0LogH6 q11EdgeS003G014082E0LogH5 q11EdgeS003G014082E0LogH6_exact hBridge32
theorem q11EdgeS003G014082E0LogH4_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 4 2 = q11EdgeS003G014082E0LogH4 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH4 = N3.frac (39863800063966378213788596) (350630666843814314226841275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38958962982646034914093475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100537453480038144410569 : Int) * (1 : Int) * (38958962982646034914093475 : Int) = (100537453480038144410569 : Int) * 3541723907513275901281225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH5) = N3.frac (100537453480038144410569) (38958962982646034914093475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38958962982646034914093475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350630666843814314226841275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38958962982646034914093475 + (100537453480038144410569 : Int) * 9) * (350630666843814314226841275 : Int) = (39863800063966378213788596 : Int) * 9 * 38958962982646034914093475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH5)) = N3.frac (39863800063966378213788596) (350630666843814314226841275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350630666843814314226841275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350630666843814314226841275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39863800063966378213788596 : Int) * 350630666843814314226841275 = (39863800063966378213788596 : Int) * 350630666843814314226841275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH5)) = q11EdgeS003G014082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 4 1 q11EdgeS003G014082E0LogH5 q11EdgeS003G014082E0LogH4 q11EdgeS003G014082E0LogH5_exact hBridge32
theorem q11EdgeS003G014082E0LogH3_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 3 3 = q11EdgeS003G014082E0LogH3 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH3 = N3.frac (1269891650079339592792875050944776168711496771059743) (8692859108276417643149767847195445255296400487933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E0LogH4 = N3.frac (39863800063966378213788596) (350630666843814314226841275) := rfl
  have hInt19 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350630666843814314226841275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1241837015468059663307109692456492179328057212561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100537453480038144410569 : Int) * (39863800063966378213788596 : Int) * (1241837015468059663307109692456492179328057212561875 : Int) = (4007804944468561355109336926897712769062794071124 : Int) * 3541723907513275901281225 * 350630666843814314226841275 := rfl
  have hBridge23 : ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH4) = N3.frac (4007804944468561355109336926897712769062794071124) (1241837015468059663307109692456492179328057212561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1241837015468059663307109692456492179328057212561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8692859108276417643149767847195445255296400487933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1241837015468059663307109692456492179328057212561875 + (4007804944468561355109336926897712769062794071124 : Int) * 7) * (8692859108276417643149767847195445255296400487933125 : Int) = (1269891650079339592792875050944776168711496771059743 : Int) * 7 * 1241837015468059663307109692456492179328057212561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH4)) = N3.frac (1269891650079339592792875050944776168711496771059743) (8692859108276417643149767847195445255296400487933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8692859108276417643149767847195445255296400487933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8692859108276417643149767847195445255296400487933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1269891650079339592792875050944776168711496771059743 : Int) * 8692859108276417643149767847195445255296400487933125 = (1269891650079339592792875050944776168711496771059743 : Int) * 8692859108276417643149767847195445255296400487933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH4)) = q11EdgeS003G014082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 3 2 q11EdgeS003G014082E0LogH4 q11EdgeS003G014082E0LogH3 q11EdgeS003G014082E0LogH4_exact hBridge32
theorem q11EdgeS003G014082E0LogH2_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 2 4 = q11EdgeS003G014082E0LogH2 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH2 = N3.frac (6285213058379965486802296928216077029529735078194151841135965378502143239392) (30787706928427125024571411691477060483597845928495187904140819589339618078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E0LogH3 = N3.frac (1269891650079339592792875050944776168711496771059743) (8692859108276417643149767847195445255296400487933125) := rfl
  have hInt19 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8692859108276417643149767847195445255296400487933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100537453480038144410569 : Int) * (1269891650079339592792875050944776168711496771059743 : Int) * (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) = (127671672694540481888014589920664932810165892495114260307801460634219623767 : Int) * 3541723907513275901281225 * 8692859108276417643149767847195445255296400487933125 := rfl
  have hBridge23 : ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH3) = N3.frac (127671672694540481888014589920664932810165892495114260307801460634219623767) (30787706928427125024571411691477060483597845928495187904140819589339618078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30787706928427125024571411691477060483597845928495187904140819589339618078125 + (127671672694540481888014589920664932810165892495114260307801460634219623767 : Int) * 5) * (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) = (6285213058379965486802296928216077029529735078194151841135965378502143239392 : Int) * 5 * 30787706928427125024571411691477060483597845928495187904140819589339618078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH3)) = N3.frac (6285213058379965486802296928216077029529735078194151841135965378502143239392) (30787706928427125024571411691477060483597845928495187904140819589339618078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6285213058379965486802296928216077029529735078194151841135965378502143239392 : Int) * 30787706928427125024571411691477060483597845928495187904140819589339618078125 = (6285213058379965486802296928216077029529735078194151841135965378502143239392 : Int) * 30787706928427125024571411691477060483597845928495187904140819589339618078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH3)) = q11EdgeS003G014082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 2 3 q11EdgeS003G014082E0LogH3 q11EdgeS003G014082E0LogH2 q11EdgeS003G014082E0LogH3_exact hBridge32
theorem q11EdgeS003G014082E0LogH1_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 1 5 = q11EdgeS003G014082E0LogH1 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH1 = N3.frac (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423) (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E0LogH2 = N3.frac (6285213058379965486802296928216077029529735078194151841135965378502143239392) (30787706928427125024571411691477060483597845928495187904140819589339618078125) := rfl
  have hInt19 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30787706928427125024571411691477060483597845928495187904140819589339618078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100537453480038144410569 : Int) * (6285213058379965486802296928216077029529735078194151841135965378502143239392 : Int) * (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) = (631899315469004050040803966947203380509404448263629615288079908642972835537419458722129816101934048 : Int) * 3541723907513275901281225 * 30787706928427125024571411691477060483597845928495187904140819589339618078125 := rfl
  have hBridge23 : ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH2) = N3.frac (631899315469004050040803966947203380509404448263629615288079908642972835537419458722129816101934048) (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 + (631899315469004050040803966947203380509404448263629615288079908642972835537419458722129816101934048 : Int) * 3) * (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) = (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423 : Int) * 3 * 109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH2)) = N3.frac (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423) (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423 : Int) * 109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 = (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423 : Int) * 109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH2)) = q11EdgeS003G014082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 1 4 q11EdgeS003G014082E0LogH2 q11EdgeS003G014082E0LogH1 q11EdgeS003G014082E0LogH2_exact hBridge32
theorem q11EdgeS003G014082E0LogH0_exact : hsum (q11EdgeS003G014082E0LogY ^ 2) 0 6 = q11EdgeS003G014082E0LogH0 := by
  have hBridge1 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt2 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge6 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge8 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E0LogH0 = N3.frac (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812) (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E0LogH1 = N3.frac (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423) (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125) := rfl
  have hInt19 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100537453480038144410569 : Int) * (36979085210776495592998530369352893369397201045643574935174786042323402073365236354532973769317168423 : Int) * (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) = (3717783059112808465767260655268378089893393767748128636322753532030206571664868111502426946893784102288392803607107434262687 : Int) * 3541723907513275901281225 * 109041557685922474628873179207217069966663389792139835959660118401041287713483450687432531859645703125 := rfl
  have hBridge23 : ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH1) = N3.frac (3717783059112808465767260655268378089893393767748128636322753532030206571664868111502426946893784102288392803607107434262687) (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 + (3717783059112808465767260655268378089893393767748128636322753532030206571664868111502426946893784102288392803607107434262687 : Int) * 1) * (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) = (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812 : Int) * 1 * 386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH1)) = N3.frac (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812) (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812 : Int) * 386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 = (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812 : Int) * 386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082E0LogY ^ 2) * q11EdgeS003G014082E0LogH1)) = q11EdgeS003G014082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 0 5 q11EdgeS003G014082E0LogH1 q11EdgeS003G014082E0LogH0 q11EdgeS003G014082E0LogH1_exact hBridge32
theorem q11EdgeS003G014082E0LogP0_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082E0LogP0 := by
  have hBridge1 : q11EdgeS003G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082E0LogP1_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082E0LogP1 := by
  have hBridge1 : q11EdgeS003G014082E0LogP1 = N3.frac (100537453480038144410569) (3541723907513275901281225) := rfl
  have hBridge2 : q11EdgeS003G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt4 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge8 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge10 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (100537453480038144410569 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1 * 3541723907513275901281225 := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogP0 * (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100537453480038144410569 : Int) * 3541723907513275901281225 = (100537453480038144410569 : Int) * 3541723907513275901281225 := rfl
  have hBridge19 : (q11EdgeS003G014082E0LogP0 * (q11EdgeS003G014082E0LogY ^ 2)) = q11EdgeS003G014082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 0 q11EdgeS003G014082E0LogP0 q11EdgeS003G014082E0LogP1 q11EdgeS003G014082E0LogP0_exact hBridge19
theorem q11EdgeS003G014082E0LogP2_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082E0LogP2 := by
  have hBridge1 : q11EdgeS003G014082E0LogP2 = N3.frac (10107779552250833994206207170656297656438903761) (12543808237051107710172825176328203831596537500625) := rfl
  have hBridge2 : q11EdgeS003G014082E0LogP1 = N3.frac (100537453480038144410569) (3541723907513275901281225) := rfl
  have hBridge3 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt4 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge8 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge10 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge9.trans hBridge8
  have hInt11 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12543808237051107710172825176328203831596537500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100537453480038144410569 : Int) * (100537453480038144410569 : Int) * (12543808237051107710172825176328203831596537500625 : Int) = (10107779552250833994206207170656297656438903761 : Int) * 3541723907513275901281225 * 3541723907513275901281225 := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogP1 * (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (10107779552250833994206207170656297656438903761) (12543808237051107710172825176328203831596537500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12543808237051107710172825176328203831596537500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12543808237051107710172825176328203831596537500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10107779552250833994206207170656297656438903761 : Int) * 12543808237051107710172825176328203831596537500625 = (10107779552250833994206207170656297656438903761 : Int) * 12543808237051107710172825176328203831596537500625 := rfl
  have hBridge19 : (q11EdgeS003G014082E0LogP1 * (q11EdgeS003G014082E0LogY ^ 2)) = q11EdgeS003G014082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 1 q11EdgeS003G014082E0LogP1 q11EdgeS003G014082E0LogP2 q11EdgeS003G014082E0LogP1_exact hBridge19
theorem q11EdgeS003G014082E0LogP3_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082E0LogP3 := by
  have hBridge1 : q11EdgeS003G014082E0LogP3 = N3.frac (1016210416520899007276891141747047610436825095000727216331523862250009) (44426705524425865836322383393184791462623154297972854118529321196738265625) := rfl
  have hBridge2 : q11EdgeS003G014082E0LogP2 = N3.frac (10107779552250833994206207170656297656438903761) (12543808237051107710172825176328203831596537500625) := rfl
  have hBridge3 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt4 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge8 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge10 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge9.trans hBridge8
  have hInt11 : (12543808237051107710172825176328203831596537500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44426705524425865836322383393184791462623154297972854118529321196738265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10107779552250833994206207170656297656438903761 : Int) * (100537453480038144410569 : Int) * (44426705524425865836322383393184791462623154297972854118529321196738265625 : Int) = (1016210416520899007276891141747047610436825095000727216331523862250009 : Int) * 12543808237051107710172825176328203831596537500625 * 3541723907513275901281225 := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogP2 * (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (1016210416520899007276891141747047610436825095000727216331523862250009) (44426705524425865836322383393184791462623154297972854118529321196738265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44426705524425865836322383393184791462623154297972854118529321196738265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44426705524425865836322383393184791462623154297972854118529321196738265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016210416520899007276891141747047610436825095000727216331523862250009 : Int) * 44426705524425865836322383393184791462623154297972854118529321196738265625 = (1016210416520899007276891141747047610436825095000727216331523862250009 : Int) * 44426705524425865836322383393184791462623154297972854118529321196738265625 := rfl
  have hBridge19 : (q11EdgeS003G014082E0LogP2 * (q11EdgeS003G014082E0LogY ^ 2)) = q11EdgeS003G014082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 2 q11EdgeS003G014082E0LogP2 q11EdgeS003G014082E0LogP3 q11EdgeS003G014082E0LogP2_exact hBridge19
theorem q11EdgeS003G014082E0LogP4_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082E0LogP4 := by
  have hBridge1 : q11EdgeS003G014082E0LogP4 = N3.frac (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121) (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625) := rfl
  have hBridge2 : q11EdgeS003G014082E0LogP3 = N3.frac (1016210416520899007276891141747047610436825095000727216331523862250009) (44426705524425865836322383393184791462623154297972854118529321196738265625) := rfl
  have hBridge3 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt4 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge8 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge10 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge9.trans hBridge8
  have hInt11 : (44426705524425865836322383393184791462623154297972854118529321196738265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016210416520899007276891141747047610436825095000727216331523862250009 : Int) * (100537453480038144410569 : Int) * (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 : Int) = (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121 : Int) * 44426705524425865836322383393184791462623154297972854118529321196738265625 * 3541723907513275901281225 := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogP3 * (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121) (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121 : Int) * 157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 = (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121 : Int) * 157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 := rfl
  have hBridge19 : (q11EdgeS003G014082E0LogP3 * (q11EdgeS003G014082E0LogY ^ 2)) = q11EdgeS003G014082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 3 q11EdgeS003G014082E0LogP3 q11EdgeS003G014082E0LogP4 q11EdgeS003G014082E0LogP3_exact hBridge19
theorem q11EdgeS003G014082E0LogP5_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082E0LogP5 := by
  have hBridge1 : q11EdgeS003G014082E0LogP5 = N3.frac (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849) (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625) := rfl
  have hBridge2 : q11EdgeS003G014082E0LogP4 = N3.frac (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121) (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625) := rfl
  have hBridge3 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt4 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge8 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge10 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge9.trans hBridge8
  have hInt11 : (157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102167207476900070139230892314720439316014184027528285703961026726763530095300404943419945121 : Int) * (100537453480038144410569 : Int) * (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 : Int) = (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849 : Int) * 157347125087911218800682798278812510774406045876103659393448944301646879817436436778401921875390625 * 3541723907513275901281225 := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogP4 * (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849) (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849 : Int) * 557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 = (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849 : Int) * 557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 := rfl
  have hBridge19 : (q11EdgeS003G014082E0LogP4 * (q11EdgeS003G014082E0LogY ^ 2)) = q11EdgeS003G014082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 4 q11EdgeS003G014082E0LogP4 q11EdgeS003G014082E0LogP5 q11EdgeS003G014082E0LogP4_exact hBridge19
theorem q11EdgeS003G014082E0LogP6_exact : (q11EdgeS003G014082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082E0LogP6 := by
  have hBridge1 : q11EdgeS003G014082E0LogP6 = N3.frac (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081) (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625) := rfl
  have hBridge2 : q11EdgeS003G014082E0LogP5 = N3.frac (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849) (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625) := rfl
  have hBridge3 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hInt4 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge8 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge10 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge9.trans hBridge8
  have hInt11 : (557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10271630868894246084140350041928871407089279968887510157918304337203177700509884878896775691050244238681678872383849 : Int) * (100537453480038144410569 : Int) * (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 : Int) = (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081 : Int) * 557280074702337127763393414878505156189389737028499609763400025613131045718219720974324194335139597249900688253234853515625 * 3541723907513275901281225 := rfl
  have hBridge15 : (q11EdgeS003G014082E0LogP5 * (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081) (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081 : Int) * 1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 = (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081 : Int) * 1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 := rfl
  have hBridge19 : (q11EdgeS003G014082E0LogP5 * (q11EdgeS003G014082E0LogY ^ 2)) = q11EdgeS003G014082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0LogY ^ 2) 5 q11EdgeS003G014082E0LogP5 q11EdgeS003G014082E0LogP6 q11EdgeS003G014082E0LogP5_exact hBridge19
def q11EdgeS003G014082E0LogPositive : QI := ⟨((1912305014435 : Rat) / 1099511627776), ((1912305014837 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082E0LogPositive_exact : logPos q11EdgeS003G014082E0LogArgument q11EdgeS003G014082E0LogK = q11EdgeS003G014082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082E0LogArgument q11EdgeS003G014082E0LogK q11EdgeS003G014082E0LogDown q11EdgeS003G014082E0LogUp q11EdgeS003G014082E0LogY q11EdgeS003G014082E0LogH0 q11EdgeS003G014082E0LogP6 q11EdgeS003G014082E0LogPositive
    q11EdgeS003G014082E0LogDown_exact q11EdgeS003G014082E0LogUp_exact q11EdgeS003G014082E0LogY_exact q11EdgeS003G014082E0LogH0_exact q11EdgeS003G014082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0LogDown = N3.frac (782435211939) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082E0LogUp = N3.frac (195608802985) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G014082E0LogY = N3.frac (-317076415837) (1881946839715) := rfl
  have hBridge7 : q11EdgeS003G014082E0LogH0 = N3.frac (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812) (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125) := rfl
  have hBridge8 : q11EdgeS003G014082E0LogP6 = N3.frac (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081) (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (782435211939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782435211938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1881946839715 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881946839714 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-317076415837 : Int) * 1 < (0 : Int) * 1881946839715 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317076415836 rfl
  have hBridge16 : q11EdgeS003G014082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082E0LogY) = N3.frac (317076415837) (1881946839715) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-317076415837) (1881946839715))
  have hInt18 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-317076415837 : Int) * (389912874827832438005798897166072451329140481528498358202358971281930021254391134746709093621145524996469569763098860920590812 : Int) * (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) = (-123632176839109927894484214135225589425708490676920562791542952972536784383191571803193832236287702620072263259120816002998280941433489644 : Int) * 1881946839715 * 386195091768719629540031636510804073239247087760750229566036217749899814682726266635206666674251740894181176959491753486328125 := rfl
  have hBridge22 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0) = N3.frac (-123632176839109927894484214135225589425708490676920562791542952972536784383191571803193832236287702620072263259120816002998280941433489644) (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-123632176839109927894484214135225589425708490676920562791542952972536784383191571803193832236287702620072263259120816002998280941433489644 : Int) * (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) = (-247264353678219855788968428270451178851416981353841125583085905945073568766383143606387664472575405240144526518241632005996561882866979288 : Int) * 1 * 726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) = N3.frac (-247264353678219855788968428270451178851416981353841125583085905945073568766383143606387664472575405240144526518241632005996561882866979288) (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3714459008020786555383401415489191614275424006315731808800288861634556010390296631510442395964232008499862507803363027790659188031625689753334737192313232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317076415837 : Int) * (1032683610645579050029008924465015128590559338314370718087110808675686505200184494723619734130422345944827025375638076331050942492020500081 : Int) * (3714459008020786555383401415489191614275424006315731808800288861634556010390296631510442395964232008499862507803363027790659188031625689753334737192313232421875 : Int) = (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * 1881946839715 * 1973732163754051746782234381988243840693222504049742564702021812993735905469843858378777529976449071506796915253355481942234617203726411133056640625 := rfl
  have hBridge32 : ((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) = N3.frac (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797) (3714459008020786555383401415489191614275424006315731808800288861634556010390296631510442395964232008499862507803363027790659188031625689753334737192313232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1881946839715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-317076415837 : Int) * (-317076415837 : Int) * (3541723907513275901281225 : Int) = (100537453480038144410569 : Int) * 1881946839715 * 1881946839715 := rfl
  have hBridge37 : (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) = N3.frac (100537453480038144410569) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082E0LogY ^ 2) = (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogY) := pow_two q11EdgeS003G014082E0LogY
  have hBridge39 : (q11EdgeS003G014082E0LogY ^ 2) = N3.frac (100537453480038144410569) (3541723907513275901281225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3541723907513275901281225 - (100537453480038144410569 : Int) * 1) * (3541723907513275901281225 : Int) = (3441186454033237756870656 : Int) * 1 * 3541723907513275901281225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2)) = N3.frac (3441186454033237756870656) (3541723907513275901281225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3714459008020786555383401415489191614275424006315731808800288861634556010390296631510442395964232008499862507803363027790659188031625689753334737192313232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3541723907513275901281225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3609018194599335905731282368752132837135069240774755156881335668712118630555670705249479657069528023243820866612611927180376283739571408917244569190400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3441186454033237756870656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * 3541723907513275901281225 * (3609018194599335905731282368752132837135069240774755156881335668712118630555670705249479657069528023243820866612611927180376283739571408917244569190400000000000 : Int) = (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * 3714459008020786555383401415489191614275424006315731808800288861634556010390296631510442395964232008499862507803363027790659188031625689753334737192313232421875 * (3441186454033237756870656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))) = N3.frac (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797) (3609018194599335905731282368752132837135069240774755156881335668712118630555670705249479657069528023243820866612611927180376283739571408917244569190400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3609018194599335905731282368752132837135069240774755156881335668712118630555670705249479657069528023243820866612611927180376283739571408917244569190400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * (1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 : Int) = (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * 1 * 3609018194599335905731282368752132837135069240774755156881335668712118630555670705249479657069528023243820866612611927180376283739571408917244569190400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2)))) = N3.frac (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797) (1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G014082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G014082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((195608802985 : Int) * 1099511627776 - (782435211939 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G014082E0LogUp - q11EdgeS003G014082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (782435211939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (782435211939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (782435211939 : Int) = (1 : Int) * 1099511627776 * (782435211939 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082E0LogUp - q11EdgeS003G014082E0LogDown) / q11EdgeS003G014082E0LogDown) = N3.frac (1) (782435211939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9263146699471628824710291413130474281980011051321871569328761549694437818426221476806997786478455259659140224305703946429632461598233282887594394255360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-247264353678219855788968428270451178851416981353841125583085905945073568766383143606387664472575405240144526518241632005996561882866979288 : Int) * 1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 - (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * 726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375) * (9263146699471628824710291413130474281980011051321871569328761549694437818426221476806997786478455259659140224305703946429632461598233282887594394255360000000000 : Int) = (-3151417573691129872347132393052955735038687655636623715731634032283206851509374338108007707028684683114757177337725410799481292912131784914837194274094266771591 : Int) * 726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 * 1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) = N3.frac (-3151417573691129872347132393052955735038687655636623715731634032283206851509374338108007707028684683114757177337725410799481292912131784914837194274094266771591) (9263146699471628824710291413130474281980011051321871569328761549694437818426221476806997786478455259659140224305703946429632461598233282887594394255360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9263146699471628824710291413130474281980011051321871569328761549694437818426221476806997786478455259659140224305703946429632461598233282887594394255360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (452302084935138126206557197906761439549805227115325760221130935043673721602842845547216688792893323225543956264926950509259397538976234515995820032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3151417573691129872347132393052955735038687655636623715731634032283206851509374338108007707028684683114757177337725410799481292912131784914837194274094266771591 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 9263146699471628824710291413130474281980011051321871569328761549694437818426221476806997786478455259659140224305703946429632461598233282887594394255360000000000) * (452302084935138126206557197906761439549805227115325760221130935043673721602842845547216688792893323225543956264926950509259397538976234515995820032000000000000000000000 : Int) = (786657933587140517170358231196874729928758084442720826303715682575594126655091857623643613247717807278978683266140531586981234155874263550479885624646674211384068727157 : Int) * 9263146699471628824710291413130474281980011051321871569328761549694437818426221476806997786478455259659140224305703946429632461598233282887594394255360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogK : Rat) * L2.lo)) = N3.frac (786657933587140517170358231196874729928758084442720826303715682575594126655091857623643613247717807278978683266140531586981234155874263550479885624646674211384068727157) (452302084935138126206557197906761439549805227115325760221130935043673721602842845547216688792893323225543956264926950509259397538976234515995820032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-247264353678219855788968428270451178851416981353841125583085905945073568766383143606387664472575405240144526518241632005996561882866979288 : Int) * 1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 + (327439617957112222892653460646653259671476220467790976441165043961549321594302961778106183204997177355239044557041569819955055916830665138011848182797 : Int) * 726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375) * (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 : Int) = (-47271263554941246919811703570325703085995712845142017783934700112308686002562019546097459491601918033151792347359068300207817641408898162530635482857589381423127 : Int) * 726798632467586316504748097412627335086150459917361150549262615893655544500020852894547633103507473138141294211554678046199048303271484375 * 1804509097299667952865641184376066418567534620387377578440667834356059315277835352624739828534764011621910433306305963590188141869785704458622284595200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) = N3.frac (-47271263554941246919811703570325703085995712845142017783934700112308686002562019546097459491601918033151792347359068300207817641408898162530635482857589381423127) (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (782435211939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-47271263554941246919811703570325703085995712845142017783934700112308686002562019546097459491601918033151792347359068300207817641408898162530635482857589381423127 : Int) * 782435211939 + (1 : Int) * 138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000) * (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 : Int) = (-47271263554763663909267302104899498749235935757333696386295280378734711794722522422398733817817022942185391119695713115916788794616408400990717242703989381423127 : Int) * 138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 * 782435211939 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogUp - q11EdgeS003G014082E0LogDown) / q11EdgeS003G014082E0LogDown)) = N3.frac (-47271263554763663909267302104899498749235935757333696386295280378734711794722522422398733817817022942185391119695713115916788794616408400990717242703989381423127) (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1356906254805414378619671593720284318649415681345977280663392805131021164808528536641650066378679969676631868794780851527778192616928703547987460096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-47271263554763663909267302104899498749235935757333696386295280378734711794722522422398733817817022942185391119695713115916788794616408400990717242703989381423127 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000) * (1356906254805414378619671593720284318649415681345977280663392805131021164808528536641650066378679969676631868794780851527778192616928703547987460096000000000000000000000 : Int) = (2359973801255594248545806386875497828198933845035257505203806526269974520575997124813876459757239625655220048243360056994928975018006824345982373008503939800955719343009 : Int) * 138947200492074432370654371196957114229700165769828073539931423245416567276393322152104966797176828894887103364585559196444486923973499243313915913830400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogUp - q11EdgeS003G014082E0LogDown) / q11EdgeS003G014082E0LogDown)) + ((q11EdgeS003G014082E0LogK : Rat) * L2.hi)) = N3.frac (2359973801255594248545806386875497828198933845035257505203806526269974520575997124813876459757239625655220048243360056994928975018006824345982373008503939800955719343009) (1356906254805414378619671593720284318649415681345977280663392805131021164808528536641650066378679969676631868794780851527778192616928703547987460096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (452302084935138126206557197906761439549805227115325760221130935043673721602842845547216688792893323225543956264926950509259397538976234515995820032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1912305014435 : Int) * 452302084935138126206557197906761439549805227115325760221130935043673721602842845547216688792893323225543956264926950509259397538976234515995820032000000000000000000000 ≤ (786657933587140517170358231196874729928758084442720826303715682575594126655091857623643613247717807278978683266140531586981234155874263550479885624646674211384068727157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431462301073842145573292585537521199524156254137045975072894823690599403369338849937635002172357338831167332541858484759369207540032324408145145103658516110249486712832 rfl
  have hInt115 : (786657933587140517170358231196874729928758084442720826303715682575594126655091857623643613247717807278978683266140531586981234155874263550479885624646674211384068727157 : Int) * 1099511627776 < ((1912305014435 : Int)+1) * 452302084935138126206557197906761439549805227115325760221130935043673721602842845547216688792893323225543956264926950509259397538976234515995820032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20839783861295980633264612369240240025648972978279785148236111353074318233503995609581686620535984394376623723068465749890189998943910107850674928341483889750513287167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogK : Rat) * L2.lo))) = N3.frac (1912305014435) 1099511627776 := root129_rdn_cert (1912305014435 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1356906254805414378619671593720284318649415681345977280663392805131021164808528536641650066378679969676631868794780851527778192616928703547987460096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1912305014837 : Int)-1) * 1356906254805414378619671593720284318649415681345977280663392805131021164808528536641650066378679969676631868794780851527778192616928703547987460096000000000000000000000 < (2359973801255594248545806386875497828198933845035257505203806526269974520575997124813876459757239625655220048243360056994928975018006824345982373008503939800955719343009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523605245364293101299751324353540303404383510029790192298705259556639456561147498448714398092349817412263929957902401122812244639179835560135156801936415328834875817983 rfl
  have hInt119 : (2359973801255594248545806386875497828198933845035257505203806526269974520575997124813876459757239625655220048243360056994928975018006824345982373008503939800955719343009 : Int) * 1099511627776 ≤ (1912305014837 : Int) * 1356906254805414378619671593720284318649415681345977280663392805131021164808528536641650066378679969676631868794780851527778192616928703547987460096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833301009441121277319920269366744015245032171316187088364687545574381708247381038192935668286330152264367938836878450404965947977748867987852303294063584671165124182016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogUp - q11EdgeS003G014082E0LogDown) / q11EdgeS003G014082E0LogDown)) + ((q11EdgeS003G014082E0LogK : Rat) * L2.hi))) = N3.frac (1912305014837) 1099511627776 := root129_rup_cert (1912305014837 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082E0LogPositive.lo = N3.frac (1912305014435) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G014082E0LogPositive.hi = N3.frac (1912305014837) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1912305014435 : Int) * 1099511627776 = (1912305014435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogK : Rat) * L2.lo))) = q11EdgeS003G014082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1912305014837 : Int) * 1099511627776 = (1912305014837 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082E0LogY * q11EdgeS003G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E0LogY) * q11EdgeS003G014082E0LogP6) / ((1 : Rat) - (q11EdgeS003G014082E0LogY ^ 2))))) + ((q11EdgeS003G014082E0LogUp - q11EdgeS003G014082E0LogDown) / q11EdgeS003G014082E0LogDown)) + ((q11EdgeS003G014082E0LogK : Rat) * L2.hi))) = q11EdgeS003G014082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082E0LogValue : QI := ⟨((1912305014435 : Rat) / 1099511627776), ((1912305014837 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082E0LogValue_exact : logI q11EdgeS003G014082E0LogArgument = q11EdgeS003G014082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082E0LogArgument q11EdgeS003G014082E0LogK q11EdgeS003G014082E0LogPositive q11EdgeS003G014082E0LogValue q11EdgeS003G014082E0LogK_exact q11EdgeS003G014082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0LogArgument = N3.frac (234177384600913549091237600074950318477521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (234177384600913549091237600074950318477521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234177384600913549091237600074950318477520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082E0LogPositive.lo = N3.frac (1912305014435) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082E0LogPositive.hi = N3.frac (1912305014837) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082E0LogValue.lo = N3.frac (1912305014435) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082E0LogValue.hi = N3.frac (1912305014837) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1912305014435 : Int) * 1099511627776 = (1912305014435 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082E0LogPositive.lo = q11EdgeS003G014082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1912305014837 : Int) * 1099511627776 = (1912305014837 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082E0LogPositive.hi = q11EdgeS003G014082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082E0AtanMagnitude : Rat := ((480856967437222473289 : Rat) / 54350358490000000000)
def q11EdgeS003G014082E0AtanReduced : Rat := ((54350358490000000000 : Rat) / 480856967437222473289)
def q11EdgeS003G014082E0AtanRatio : Rat := ((54350358490000000000 : Rat) / 480856967437222473289)
def q11EdgeS003G014082E0AtanDown : Rat := ((124275730997 : Rat) / 1099511627776)
def q11EdgeS003G014082E0AtanUp : Rat := ((62137865499 : Rat) / 549755813888)
def q11EdgeS003G014082E0AtanIndex : Nat := 0
theorem q11EdgeS003G014082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082E0AtanArgument = q11EdgeS003G014082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082E0AtanArgument = N3.frac (480856967437222473289) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (480856967437222473289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480856967437222473289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082E0AtanMagnitude = N3.frac (480856967437222473289) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (480856967437222473289 : Int) * 54350358490000000000 = (480856967437222473289 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082E0AtanArgument = q11EdgeS003G014082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082E0AtanMagnitude = q11EdgeS003G014082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G014082E0AtanMagnitude = N3.frac (480856967437222473289) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (480856967437222473289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426506608947222473288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (480856967437222473289 : Int) = (54350358490000000000 : Int) * 1 * (480856967437222473289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082E0AtanMagnitude) = N3.frac (54350358490000000000) (480856967437222473289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082E0AtanReduced = N3.frac (54350358490000000000) (480856967437222473289) := rfl
  have hInt14 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 480856967437222473289 = (54350358490000000000 : Int) * 480856967437222473289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082E0AtanMagnitude) = q11EdgeS003G014082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082E0AtanIndex_exact : atIdx q11EdgeS003G014082E0AtanReduced = q11EdgeS003G014082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G014082E0AtanReduced = N3.frac (54350358490000000000) (480856967437222473289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (480856967437222473289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480856967437222473288 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54350358490000000000 : Int) * 8 < (1 : Int) * 480856967437222473289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46054099517222473288 rfl
  have hBridge13 : q11EdgeS003G014082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G014082E0AtanIndex]
theorem q11EdgeS003G014082E0AtanRatio_exact : (q11EdgeS003G014082E0AtanReduced - (q11EdgeS003G014082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082E0AtanReduced * ((q11EdgeS003G014082E0AtanIndex : Rat) / 4)) = q11EdgeS003G014082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G014082E0AtanReduced = N3.frac (54350358490000000000) (480856967437222473289) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G014082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G014082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 1 - (0 : Int) * 480856967437222473289) * (480856967437222473289 : Int) = (54350358490000000000 : Int) * 480856967437222473289 * 1 := rfl
  have hBridge16 : (q11EdgeS003G014082E0AtanReduced - ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (54350358490000000000) (480856967437222473289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 480856967437222473289 * 1 := rfl
  have hBridge22 : (q11EdgeS003G014082E0AtanReduced * ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082E0AtanReduced * ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54350358490000000000 : Int) * 1 * (480856967437222473289 : Int) = (54350358490000000000 : Int) * 480856967437222473289 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082E0AtanReduced - ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082E0AtanReduced * ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54350358490000000000) (480856967437222473289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082E0AtanRatio = N3.frac (54350358490000000000) (480856967437222473289) := rfl
  have hInt35 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (480856967437222473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54350358490000000000 : Int) * 480856967437222473289 = (54350358490000000000 : Int) * 480856967437222473289 := rfl
  have hBridge38 : ((q11EdgeS003G014082E0AtanReduced - ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082E0AtanReduced * ((q11EdgeS003G014082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082E0AtanDown_exact : rdn q11EdgeS003G014082E0AtanRatio = q11EdgeS003G014082E0AtanDown := by
  have hBridge1 : q11EdgeS003G014082E0AtanRatio = N3.frac (54350358490000000000) (480856967437222473289) := rfl
  have hInt2 : 0 < (480856967437222473289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124275730997 : Int) * 480856967437222473289 ≤ (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287592842933218160867 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 < ((124275730997 : Int)+1) * 480856967437222473289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193264124504004312421 rfl
  have hBridge5 : (rdn q11EdgeS003G014082E0AtanRatio) = N3.frac (124275730997) 1099511627776 := root129_rdn_cert (124275730997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124275730997 : Int) * 1099511627776 = (124275730997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082E0AtanRatio) = q11EdgeS003G014082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082E0AtanUp_exact : rup q11EdgeS003G014082E0AtanRatio = q11EdgeS003G014082E0AtanUp := by
  have hBridge1 : q11EdgeS003G014082E0AtanRatio = N3.frac (54350358490000000000) (480856967437222473289) := rfl
  have hInt2 : 0 < (480856967437222473289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124275730998 : Int)-1) * 480856967437222473289 < (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287592842933218160866 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 ≤ (124275730998 : Int) * 480856967437222473289 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193264124504004312422 rfl
  have hBridge5 : (rup q11EdgeS003G014082E0AtanRatio) = N3.frac (124275730998) 1099511627776 := root129_rup_cert (124275730998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082E0AtanUp = N3.frac (62137865499) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124275730998 : Int) * 549755813888 = (62137865499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082E0AtanRatio) = q11EdgeS003G014082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082E0AtanH0 : Rat := ((809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G014082E0AtanH1 : Rat := ((222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G014082E0AtanH2 : Rat := ((110305607931718058765288633638220176788976619545367806554435304817036147783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G014082E0AtanH3 : Rat := ((13024182447043236506136177785097401876206636157069 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G014082E0AtanH4 : Rat := ((1196289445447942960203805 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G014082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082E0AtanP1 : Rat := ((15444457314838706614009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082E0AtanP2 : Rat := ((238531261749874831594766378608034441715052081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082E0AtanP3 : Rat := ((3683985890350560528285839896500566275517682313505054427664599202729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082E0AtanP4 : Rat := ((56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082E0AtanP5 : Rat := ((878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082E0AtanP6 : Rat := ((13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082E0AtanH6_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 6 0 = q11EdgeS003G014082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082E0AtanH5_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 5 1 = q11EdgeS003G014082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15444457314838706614009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH6)) = q11EdgeS003G014082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E0AtanDown ^ 2) 5 0 q11EdgeS003G014082E0AtanH6 q11EdgeS003G014082E0AtanH5 q11EdgeS003G014082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_235f54b7f3c81dae : q11EdgeS003G014082E0AtanH4 = N3.frac (1196289445447942960203805) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanH4_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 4 2 = q11EdgeS003G014082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH4 = N3.frac (1196289445447942960203805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_235f54b7f3c81dae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15444457314838706614009 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1404041574076246055819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH5) = N3.frac (-1404041574076246055819) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1404041574076246055819 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196289445447942960203805 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH5)) = N3.frac (1196289445447942960203805) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196289445447942960203805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196289445447942960203805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH5)) = q11EdgeS003G014082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E0AtanDown ^ 2) 4 1 q11EdgeS003G014082E0AtanH5 q11EdgeS003G014082E0AtanH4 q11EdgeS003G014082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ae103a30db9d2d9 : q11EdgeS003G014082E0AtanH3 = N3.frac (13024182447043236506136177785097401876206636157069) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanH3_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 3 3 = q11EdgeS003G014082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH3 = N3.frac (13024182447043236506136177785097401876206636157069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ae103a30db9d2d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E0AtanH4 = N3.frac (1196289445447942960203805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_235f54b7f3c81dae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15444457314838706614009 : Int) * (1196289445447942960203805 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-18476041276412822528140815621306471528108104245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH4) = N3.frac (-18476041276412822528140815621306471528108104245) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-18476041276412822528140815621306471528108104245 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13024182447043236506136177785097401876206636157069 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH4)) = N3.frac (13024182447043236506136177785097401876206636157069) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13024182447043236506136177785097401876206636157069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13024182447043236506136177785097401876206636157069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH4)) = q11EdgeS003G014082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E0AtanDown ^ 2) 3 2 q11EdgeS003G014082E0AtanH4 q11EdgeS003G014082E0AtanH3 q11EdgeS003G014082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5bf823faff8fbfeb : q11EdgeS003G014082E0AtanH2 = N3.frac (110305607931718058765288633638220176788976619545367806554435304817036147783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanH2_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 2 4 = q11EdgeS003G014082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH2 = N3.frac (110305607931718058765288633638220176788976619545367806554435304817036147783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5bf823faff8fbfeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E0AtanH3 = N3.frac (13024182447043236506136177785097401876206636157069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ae103a30db9d2d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15444457314838706614009 : Int) * (13024182447043236506136177785097401876206636157069 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-201151429864030799691821781716737941630973191559237561445177172879779621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH3) = N3.frac (-201151429864030799691821781716737941630973191559237561445177172879779621) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-201151429864030799691821781716737941630973191559237561445177172879779621 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110305607931718058765288633638220176788976619545367806554435304817036147783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH3)) = N3.frac (110305607931718058765288633638220176788976619545367806554435304817036147783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110305607931718058765288633638220176788976619545367806554435304817036147783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110305607931718058765288633638220176788976619545367806554435304817036147783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH3)) = q11EdgeS003G014082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E0AtanDown ^ 2) 2 3 q11EdgeS003G014082E0AtanH3 q11EdgeS003G014082E0AtanH2 q11EdgeS003G014082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_179c130cefb4ac1f : q11EdgeS003G014082E0AtanH1 = N3.frac (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanH1_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 1 5 = q11EdgeS003G014082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH1 = N3.frac (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_179c130cefb4ac1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E0AtanH2 = N3.frac (110305607931718058765288633638220176788976619545367806554435304817036147783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5bf823faff8fbfeb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15444457314838706614009 : Int) * (110305607931718058765288633638220176788976619545367806554435304817036147783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1703610253288753428218059393855949752531168729476359129454947924617079115873683429628036862092047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH2) = N3.frac (-1703610253288753428218059393855949752531168729476359129454947924617079115873683429628036862092047) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1703610253288753428218059393855949752531168729476359129454947924617079115873683429628036862092047 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH2)) = N3.frac (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH2)) = q11EdgeS003G014082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E0AtanDown ^ 2) 1 4 q11EdgeS003G014082E0AtanH2 q11EdgeS003G014082E0AtanH1 q11EdgeS003G014082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f03510248683f540 : q11EdgeS003G014082E0AtanH0 = N3.frac (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanH0_exact : hsum (-q11EdgeS003G014082E0AtanDown ^ 2) 0 6 = q11EdgeS003G014082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge8 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (-15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E0AtanH0 = N3.frac (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f03510248683f540
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E0AtanH1 = N3.frac (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_179c130cefb4ac1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15444457314838706614009 : Int) * (222575028518406805223259219753947022280752806117972181714984420896715992091093574322782982266248433 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-3437550527301541715089368842986803284123617791044997675327257911041768788980526681442350542502931406670141278564632097897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH1) = N3.frac (-3437550527301541715089368842986803284123617791044997675327257911041768788980526681442350542502931406670141278564632097897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-3437550527301541715089368842986803284123617791044997675327257911041768788980526681442350542502931406670141278564632097897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH1)) = N3.frac (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082E0AtanDown ^ 2)) * q11EdgeS003G014082E0AtanH1)) = q11EdgeS003G014082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E0AtanDown ^ 2) 0 5 q11EdgeS003G014082E0AtanH1 q11EdgeS003G014082E0AtanH0 q11EdgeS003G014082E0AtanH1_exact hBridge33
theorem q11EdgeS003G014082E0AtanP0_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7434896325c5dd2 : q11EdgeS003G014082E0AtanP1 = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanP1_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP1 = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7434896325c5dd2
  have hBridge2 : q11EdgeS003G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge10 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15444457314838706614009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0AtanP0 * (q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15444457314838706614009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15444457314838706614009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E0AtanP0 * (q11EdgeS003G014082E0AtanDown ^ 2)) = q11EdgeS003G014082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0AtanDown ^ 2) 0 q11EdgeS003G014082E0AtanP0 q11EdgeS003G014082E0AtanP1 q11EdgeS003G014082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5371ebc2666fbfe1 : q11EdgeS003G014082E0AtanP2 = N3.frac (238531261749874831594766378608034441715052081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanP2_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP2 = N3.frac (238531261749874831594766378608034441715052081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5371ebc2666fbfe1
  have hBridge2 : q11EdgeS003G014082E0AtanP1 = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7434896325c5dd2
  have hBridge3 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge10 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15444457314838706614009 : Int) * (15444457314838706614009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238531261749874831594766378608034441715052081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0AtanP1 * (q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (238531261749874831594766378608034441715052081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238531261749874831594766378608034441715052081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238531261749874831594766378608034441715052081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E0AtanP1 * (q11EdgeS003G014082E0AtanDown ^ 2)) = q11EdgeS003G014082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0AtanDown ^ 2) 1 q11EdgeS003G014082E0AtanP1 q11EdgeS003G014082E0AtanP2 q11EdgeS003G014082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0577c42d306e6bdf : q11EdgeS003G014082E0AtanP3 = N3.frac (3683985890350560528285839896500566275517682313505054427664599202729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanP3_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP3 = N3.frac (3683985890350560528285839896500566275517682313505054427664599202729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0577c42d306e6bdf
  have hBridge2 : q11EdgeS003G014082E0AtanP2 = N3.frac (238531261749874831594766378608034441715052081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5371ebc2666fbfe1
  have hBridge3 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge10 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238531261749874831594766378608034441715052081 : Int) * (15444457314838706614009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3683985890350560528285839896500566275517682313505054427664599202729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0AtanP2 * (q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (3683985890350560528285839896500566275517682313505054427664599202729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3683985890350560528285839896500566275517682313505054427664599202729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3683985890350560528285839896500566275517682313505054427664599202729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E0AtanP2 * (q11EdgeS003G014082E0AtanDown ^ 2)) = q11EdgeS003G014082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0AtanDown ^ 2) 2 q11EdgeS003G014082E0AtanP2 q11EdgeS003G014082E0AtanP3 q11EdgeS003G014082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c446694b8e5adab : q11EdgeS003G014082E0AtanP4 = N3.frac (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanP4_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP4 = N3.frac (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c446694b8e5adab
  have hBridge2 : q11EdgeS003G014082E0AtanP3 = N3.frac (3683985890350560528285839896500566275517682313505054427664599202729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0577c42d306e6bdf
  have hBridge3 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge10 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3683985890350560528285839896500566275517682313505054427664599202729 : Int) * (15444457314838706614009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0AtanP3 * (q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E0AtanP3 * (q11EdgeS003G014082E0AtanDown ^ 2)) = q11EdgeS003G014082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0AtanDown ^ 2) 3 q11EdgeS003G014082E0AtanP3 q11EdgeS003G014082E0AtanP4 q11EdgeS003G014082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1db4b9a96f8ea687 : q11EdgeS003G014082E0AtanP5 = N3.frac (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanP5_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP5 = N3.frac (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1db4b9a96f8ea687
  have hBridge2 : q11EdgeS003G014082E0AtanP4 = N3.frac (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c446694b8e5adab
  have hBridge3 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge10 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56897162831987299907236793638834996867555480692232110358079772907200302224742920542430561 : Int) * (15444457314838706614009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0AtanP4 * (q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E0AtanP4 * (q11EdgeS003G014082E0AtanDown ^ 2)) = q11EdgeS003G014082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0AtanDown ^ 2) 4 q11EdgeS003G014082E0AtanP4 q11EdgeS003G014082E0AtanP5 q11EdgeS003G014082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cebd27b8fcbb0d11 : q11EdgeS003G014082E0AtanP6 = N3.frac (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanP6_exact : (q11EdgeS003G014082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G014082E0AtanP6 = N3.frac (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cebd27b8fcbb0d11
  have hBridge2 : q11EdgeS003G014082E0AtanP5 = N3.frac (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1db4b9a96f8ea687
  have hBridge3 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124275730997 : Int) * (124275730997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15444457314838706614009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E0AtanDown ^ 2) = (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanDown) := pow_two q11EdgeS003G014082E0AtanDown
  have hBridge10 : (q11EdgeS003G014082E0AtanDown ^ 2) = N3.frac (15444457314838706614009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (878745802694055233992969612706902812798493503348167578445832676378798253828050890596118129802208819431312329049 : Int) * (15444457314838706614009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E0AtanP5 * (q11EdgeS003G014082E0AtanDown ^ 2)) = N3.frac (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E0AtanP5 * (q11EdgeS003G014082E0AtanDown ^ 2)) = q11EdgeS003G014082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E0AtanDown ^ 2) 5 q11EdgeS003G014082E0AtanP5 q11EdgeS003G014082E0AtanP6 q11EdgeS003G014082E0AtanP5_exact hBridge19
def q11EdgeS003G014082E0AtanSeries : QI := ⟨((1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Rat) / (4095 * 2 ^ 520)), ((1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G014082E0AtanShifted : QI := ⟨((1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Rat) / (4095 * 2 ^ 520)), ((1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G014082E0AtanPositive : QI := ⟨((390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437 : Rat) / (78105926513671875 * 2 ^ 520)), ((390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G014082E0AtanValue : QI := ⟨((801679148727 : Rat) / 549755813888), ((100209893591 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_2b1d7a9031806e58 : q11EdgeS003G014082E0AtanSeries.lo = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a0d567ba2c9418f : q11EdgeS003G014082E0AtanSeries.hi = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanSeries_exact : atser q11EdgeS003G014082E0AtanRatio = q11EdgeS003G014082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082E0AtanRatio q11EdgeS003G014082E0AtanDown q11EdgeS003G014082E0AtanUp q11EdgeS003G014082E0AtanH0 q11EdgeS003G014082E0AtanP6 q11EdgeS003G014082E0AtanSeries
    q11EdgeS003G014082E0AtanDown_exact q11EdgeS003G014082E0AtanUp_exact q11EdgeS003G014082E0AtanH0_exact q11EdgeS003G014082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0AtanDown = N3.frac (124275730997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082E0AtanUp = N3.frac (62137865499) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082E0AtanH0 = N3.frac (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f03510248683f540
  have hBridge7 : q11EdgeS003G014082E0AtanP6 = N3.frac (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cebd27b8fcbb0d11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124275730997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124275730997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G014082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (124275730997 : Int) * (809971161070074664026525170337961937129733706950160408866330439399262232146324449626895935740740485495639357892850828315543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (100659758128472357613265594941570161275959812455181764258271615417295523442478383244116196326228862509043257058017738289191052501986371 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanH0) = N3.frac (100659758128472357613265594941570161275959812455181764258271615417295523442478383244116196326228862509043257058017738289191052501986371) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124275730997 : Int) * (13571752040302012179714852815006340226197100355030752721234734965871742940487301234576076754787732510827025132833595962834022441047441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) = N3.frac (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) / (13 : Rat)) = N3.frac (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((100659758128472357613265594941570161275959812455181764258271615417295523442478383244116196326228862509043257058017738289191052501986371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanH0) - ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) / (13 : Rat))) = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((100659758128472357613265594941570161275959812455181764258271615417295523442478383244116196326228862509043257058017738289191052501986371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1686639405718558768284060668603176142800330976023215020846593652311266701275533628322682510109624977351130765405786164241346182643073068631228677 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1581972347770290382157156609363868831604130203570180106549355727219628265465546453393898151559113396622585651281586360053674366113475622052425469378812496888103 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanH0) + ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) / (13 : Rat))) = N3.frac (1581972347770290382157156609363868831604130203570180106549355727219628265465546453393898151559113396622585651281586360053674366113475622052425469378812496888103) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62137865499 : Int) * 1099511627776 - (124275730997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G014082E0AtanUp - q11EdgeS003G014082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1581972347770290382157156609363868831604130203570180106549355727219628265465546453393898151559113396622585651281586360053674366113475622052425469378812496888103 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanH0) + ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G014082E0AtanUp - q11EdgeS003G014082E0AtanDown)) = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G014082E0AtanSeries.lo = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b1d7a9031806e58
  have hBridge52 : q11EdgeS003G014082E0AtanSeries.hi = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a0d567ba2c9418f
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanH0) - ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) / (13 : Rat))) = q11EdgeS003G014082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanH0) + ((q11EdgeS003G014082E0AtanDown * q11EdgeS003G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G014082E0AtanUp - q11EdgeS003G014082E0AtanDown)) = q11EdgeS003G014082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4300ef638c1c9ac1 : q11EdgeS003G014082E0AtanShifted.lo = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_defa015870c415cb : q11EdgeS003G014082E0AtanShifted.hi = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanShifted_exact : atanS q11EdgeS003G014082E0AtanReduced = q11EdgeS003G014082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082E0AtanReduced q11EdgeS003G014082E0AtanRatio q11EdgeS003G014082E0AtanIndex q11EdgeS003G014082E0AtanSeries q11EdgeS003G014082E0AtanShifted
    q11EdgeS003G014082E0AtanIndex_exact q11EdgeS003G014082E0AtanRatio_exact q11EdgeS003G014082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0AtanSeries.lo = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b1d7a9031806e58
  have hBridge5 : q11EdgeS003G014082E0AtanSeries.hi = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a0d567ba2c9418f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G014082E0AtanSeries.lo) = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G014082E0AtanSeries.hi) = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G014082E0AtanShifted.lo = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4300ef638c1c9ac1
  have hBridge17 : q11EdgeS003G014082E0AtanShifted.hi = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_defa015870c415cb
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G014082E0AtanSeries.lo) = q11EdgeS003G014082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G014082E0AtanSeries.hi) = q11EdgeS003G014082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G014082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ff9892f4318b75f : q11EdgeS003G014082E0AtanPositive.lo = N3.frac (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecbd1a21548e5b84 : q11EdgeS003G014082E0AtanPositive.hi = N3.frac (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E0AtanPositive_exact : atanP q11EdgeS003G014082E0AtanMagnitude = q11EdgeS003G014082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082E0AtanMagnitude q11EdgeS003G014082E0AtanReduced q11EdgeS003G014082E0AtanShifted q11EdgeS003G014082E0AtanPositive
    q11EdgeS003G014082E0AtanReduced_exact q11EdgeS003G014082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0AtanMagnitude = N3.frac (480856967437222473289) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (480856967437222473289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426506608947222473288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082E0AtanShifted.lo = N3.frac (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4300ef638c1c9ac1
  have hBridge24 : q11EdgeS003G014082E0AtanShifted.hi = N3.frac (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_defa015870c415cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1581972347783073942470700597551376472260133219592220615943568784082396513215212350664365091773506050114630650903485851336616526234232481512832154907141755158823 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082E0AtanShifted.hi) = N3.frac (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1581972347769227799331553917339849873382910202600215898034461101756494911464590355372094565373270106641216587545855147671468720830003573957360333345574822821593 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082E0AtanShifted.lo) = N3.frac (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082E0AtanPositive.lo = N3.frac (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ff9892f4318b75f
  have hBridge46 : q11EdgeS003G014082E0AtanPositive.hi = N3.frac (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecbd1a21548e5b84
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082E0AtanShifted.hi) = q11EdgeS003G014082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082E0AtanShifted.lo) = q11EdgeS003G014082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082E0AtanValue_exact : atanI q11EdgeS003G014082E0AtanArgument = q11EdgeS003G014082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082E0AtanArgument q11EdgeS003G014082E0AtanMagnitude q11EdgeS003G014082E0AtanPositive q11EdgeS003G014082E0AtanValue
    q11EdgeS003G014082E0AtanMagnitude_exact q11EdgeS003G014082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0AtanArgument = N3.frac (480856967437222473289) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (480856967437222473289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480856967437222473289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082E0AtanPositive.lo = N3.frac (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ff9892f4318b75f
  have hBridge10 : q11EdgeS003G014082E0AtanPositive.hi = N3.frac (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecbd1a21548e5b84
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1603358297454 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75502107474107872277191648900713975515802783059714018301128782302721936207371417420696176367880493937911467279466128706137804060603224843841268473479097803646613522703450112 rfl
  have hInt13 : (390942144388733130231780397148584434039152152334560760928514889430695100966880870027627424574149746016526654390919258288539926892579656289004999930787384952120235498481312437 : Int) * 1099511627776 < ((1603358297454 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192588583312586146876888587269466395050740200511212987957552780744351421718171428624243644193611056532746152150581041109517089250504788847226337936090796596353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G014082E0AtanPositive.lo) = N3.frac (1603358297454) 1099511627776 := root129_rdn_cert (1603358297454 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1603358297456 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97786085926735399205096846624926065375354238179709730049447067404660290581223752616811875394479170220707947179453553204918975369586654427385747490894082576898041201645584383 rfl
  have hInt17 : (390942144388997224454982626577011438201642047705475229330822467063811225899728805035784821362561257386365726955595587799643134984164800195400470700931161492461826887462755659 : Int) * 1099511627776 ≤ (1603358297456 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170304604859958619948983389545254305191188745391217276209234495642413067344319093428127945167012380249949672250593616610735917941521359263681858918675811823101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G014082E0AtanPositive.hi) = N3.frac (1603358297456) 1099511627776 := root129_rup_cert (1603358297456 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082E0AtanValue.lo = N3.frac (801679148727) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082E0AtanValue.hi = N3.frac (100209893591) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603358297454 : Int) * 549755813888 = (801679148727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082E0AtanPositive.lo) = q11EdgeS003G014082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603358297456 : Int) * 68719476736 = (100209893591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082E0AtanPositive.hi) = q11EdgeS003G014082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082E0 : EV := ⟨⟨((44887545435 : Rat) / 549755813888), ((22443772837 : Rat) / 274877906944)⟩, ⟨((1912305014435 : Rat) / 2199023255552), ((1912305014837 : Rat) / 2199023255552)⟩, ⟨((801679148727 : Rat) / 549755813888), ((100209893591 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G014082E0AtU_exact : edge q11EdgeS003G014082E0U q11EdgeS003G014082Y = q11EdgeS003G014082E0 := by
  refine q11Edge082_exact q11EdgeS003G014082E0U q11EdgeS003G014082Y q11EdgeS003G014082E0LogArgument q11EdgeS003G014082E0AtanArgument q11EdgeS003G014082E0LogValue q11EdgeS003G014082E0AtanValue q11EdgeS003G014082E0
    q11EdgeS003G014082E0LogArgument_exact q11EdgeS003G014082E0AtanArgument_exact q11EdgeS003G014082E0LogValue_exact q11EdgeS003G014082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E0U = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (202816461802779805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202816461802779804999 rfl
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (480856967437222473289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480856967437222473289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082E0LogValue.lo = N3.frac (1912305014435) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082E0LogValue.hi = N3.frac (1912305014837) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1912305014435 : Int) * (2199023255552 : Int) = (1912305014435 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) = N3.frac (1912305014435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1912305014837 : Int) * (2199023255552 : Int) = (1912305014837 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) = N3.frac (1912305014837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082E0AtanValue.lo = N3.frac (801679148727) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082E0AtanValue.hi = N3.frac (100209893591) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1912305014435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-286718241117 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) - (1 : Rat)) = N3.frac (-286718241117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (480856967437222473289 : Int) * (-286718241117 : Int) * (445998116113086701754499727360000 : Int) = (-137870463932454970657246594023813 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) - (1 : Rat))) = N3.frac (-137870463932454970657246594023813) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (801679148727 : Int) * (174218014106674492872851456 : Int) = (68080545511360120534734375 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.lo) = N3.frac (68080545511360120534734375) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-137870463932454970657246594023813 : Int) * 174218014106674492872851456 + (68080545511360120534734375 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (36415732576626937911673405976187 : Int) * 445998116113086701754499727360000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.lo)) = N3.frac (36415732576626937911673405976187) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1912305014837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-286718240715 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) - (1 : Rat)) = N3.frac (-286718240715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (480856967437222473289 : Int) * (-286718240715 : Int) * (89199623222617340350899945472000 : Int) = (-27574092747830093949496631952327 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) - (1 : Rat))) = N3.frac (-27574092747830093949496631952327) (89199623222617340350899945472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21777251763334311609106432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (100209893591 : Int) * (21777251763334311609106432 : Int) = (8510068188930630371234375 : Int) * 40563292360555961 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.hi) = N3.frac (8510068188930630371234375) (21777251763334311609106432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21777251763334311609106432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-27574092747830093949496631952327 : Int) * 21777251763334311609106432 + (8510068188930630371234375 : Int) * 89199623222617340350899945472000) * (89199623222617340350899945472000 : Int) = (7283146554029768051079368047673 : Int) * 89199623222617340350899945472000 * 21777251763334311609106432 := rfl
  have hBridge77 : ((q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.hi)) = N3.frac (7283146554029768051079368047673) (89199623222617340350899945472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (89775090870 : Int) * 445998116113086701754499727360000 ≤ (36415732576626937911673405976187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81425308555711261833229460570112 rfl
  have hInt80 : (36415732576626937911673405976187 : Int) * 1099511627776 < ((89775090870 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364572807557375439921270266789887 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.lo))) = N3.frac (89775090870) 1099511627776 := root129_rdn_cert (89775090870 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (89199623222617340350899945472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((89775091348 : Int)-1) * 89199623222617340350899945472000 < (7283146554029768051079368047673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23981155773763437460224368181247 rfl
  have hInt84 : (7283146554029768051079368047673 : Int) * 1099511627776 ≤ (89775091348 : Int) * 89199623222617340350899945472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65218467448853902890675577290752 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.hi))) = N3.frac (89775091348) 1099511627776 := root129_rup_cert (89775091348 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082E0.g.lo = N3.frac (44887545435) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (89775090870 : Int) * 549755813888 = (44887545435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.lo))) = q11EdgeS003G014082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082E0.g.hi = N3.frac (22443772837) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (89775091348 : Int) * 274877906944 = (22443772837 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E0AtanValue.hi))) = q11EdgeS003G014082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082E0.l.lo = N3.frac (1912305014435) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1912305014435 : Int) * 2199023255552 = (1912305014435 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.lo) = q11EdgeS003G014082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082E0.l.hi = N3.frac (1912305014837) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1912305014837 : Int) * 2199023255552 = (1912305014837 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E0LogValue.hi) = q11EdgeS003G014082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082E0.a.lo = N3.frac (801679148727) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (801679148727 : Int) * 549755813888 = (801679148727 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082E0AtanValue.lo = q11EdgeS003G014082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082E0.a.hi = N3.frac (100209893591) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (100209893591 : Int) * 68719476736 = (100209893591 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G014082E0AtanValue.hi = q11EdgeS003G014082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082E0_exact : edge (q11EdgeS003G014082X) q11EdgeS003G014082Y = q11EdgeS003G014082E0 := by
  rw [q11EdgeS003G014082E0U_exact]
  exact q11EdgeS003G014082E0AtU_exact

end Li2Lean.P0.Q11Data
end
