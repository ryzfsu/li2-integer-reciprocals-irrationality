/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082P06U : Rat := ((5704234061110586426721 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082P06LogArgument : Rat := ((62806662854650456350707146845736919102811841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082P06AtanArgument : Rat := ((5704234061110586426721 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082P06U_exact : q11EdgeS004G028082X - pinnedEdge 6 = q11EdgeS004G028082P06U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (32 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (5704234061110586426721 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 6) = N3.frac (5704234061110586426721) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P06U = N3.frac (5704234061110586426721) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5704234061110586426721 : Int) * 6154378315848907645000 = (5704234061110586426721 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 6) = q11EdgeS004G028082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P06LogArgument_exact : q11EdgeS004G028082P06U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P06LogArgument := by
  have hBridge1 : q11EdgeS004G028082P06U = N3.frac (5704234061110586426721) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5704234061110586426721 : Int) * (5704234061110586426721 : Int) * (37876372454591236829372080539739446025000000 : Int) = (32538286223934173444984646845736919102811841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082P06U * q11EdgeS004G028082P06U) = N3.frac (32538286223934173444984646845736919102811841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06U ^ 2) = (q11EdgeS004G028082P06U * q11EdgeS004G028082P06U) := pow_two q11EdgeS004G028082P06U
  have hBridge8 : (q11EdgeS004G028082P06U ^ 2) = N3.frac (32538286223934173444984646845736919102811841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32538286223934173444984646845736919102811841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (62806662854650456350707146845736919102811841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P06U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (62806662854650456350707146845736919102811841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P06LogArgument = N3.frac (62806662854650456350707146845736919102811841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62806662854650456350707146845736919102811841 : Int) * 37876372454591236829372080539739446025000000 = (62806662854650456350707146845736919102811841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P06U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P06AtanArgument_exact : q11EdgeS004G028082P06U / q11EdgeS004G028082Y = q11EdgeS004G028082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P06U = N3.frac (5704234061110586426721) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5704234061110586426721 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (5704234061110586426721 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P06U / q11EdgeS004G028082Y) = N3.frac (5704234061110586426721) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P06AtanArgument = N3.frac (5704234061110586426721) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704234061110586426721 : Int) * 5501670349150000000000 = (5704234061110586426721 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P06U / q11EdgeS004G028082Y) = q11EdgeS004G028082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P06LogK : Int := 1
def q11EdgeS004G028082P06LogDown : Rat := ((455802995609 : Rat) / 549755813888)
def q11EdgeS004G028082P06LogUp : Rat := ((911605991219 : Rat) / 1099511627776)
def q11EdgeS004G028082P06LogY : Rat := ((-93952818279 : Rat) / 1005558809497)
theorem q11EdgeS004G028082P06LogK_exact : logRed q11EdgeS004G028082P06LogArgument = q11EdgeS004G028082P06LogK := by
  have hBridge1 : q11EdgeS004G028082P06LogArgument = N3.frac (62806662854650456350707146845736919102811841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18043680800625102111679040667971095115170239 : Int) * 62806662854650456350707146845736919102811841 + (29920061063408941139321367861793363211101132 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P06LogArgument.num = (62806662854650456350707146845736919102811841 : Int) ∧ q11EdgeS004G028082P06LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (-18043680800625102111679040667971095115170239) (29920061063408941139321367861793363211101132) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 62806662854650456350707146845736919102811841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (62806662854650456350707146845736919102811841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 62806662854650456350707146845736919102811841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62806662854650456350707146845736919102811841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (62806662854650456350707146845736919102811841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P06LogArgument / pow2z (1 : Int)) = N3.frac (62806662854650456350707146845736919102811841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (75752744909182473658744161079478892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75752744909182473658744161079478892049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (62806662854650456350707146845736919102811841 : Int) * 3 ≤ (4 : Int) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114590991072778525582855203780704810891564477 rfl
  have hBridge42 : (q11EdgeS004G028082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (75752744909182473658744161079478892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75752744909182473658744161079478892049999999 rfl
  have hInt45 : (2 : Int) * 75752744909182473658744161079478892050000000 ≤ (62806662854650456350707146845736919102811841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36914498745586421734633118378252973208435523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 62806662854650456350707146845736919102811841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G028082P06LogDown_exact : rdn (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK) = q11EdgeS004G028082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogArgument = N3.frac (62806662854650456350707146845736919102811841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62806662854650456350707146845736919102811841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (62806662854650456350707146845736919102811841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK) = N3.frac (62806662854650456350707146845736919102811841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (75752744909182473658744161079478892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (911605991218 : Int) * 75752744909182473658744161079478892050000000 ≤ (62806662854650456350707146845736919102811841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75565863954605723104651622843206779657295616 rfl
  have hInt18 : (62806662854650456350707146845736919102811841 : Int) * 1099511627776 < ((911605991218 : Int)+1) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186880954576750554092538236272112392704383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK)) = N3.frac (911605991218) 1099511627776 := root129_rdn_cert (911605991218 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P06LogDown = N3.frac (455802995609) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (911605991218 : Int) * 549755813888 = (455802995609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK)) = q11EdgeS004G028082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P06LogUp_exact : rup (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK) = q11EdgeS004G028082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogArgument = N3.frac (62806662854650456350707146845736919102811841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62806662854650456350707146845736919102811841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (62806662854650456350707146845736919102811841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK) = N3.frac (62806662854650456350707146845736919102811841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (75752744909182473658744161079478892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((911605991219 : Int)-1) * 75752744909182473658744161079478892050000000 < (62806662854650456350707146845736919102811841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75565863954605723104651622843206779657295615 rfl
  have hInt18 : (62806662854650456350707146845736919102811841 : Int) * 1099511627776 ≤ (911605991219 : Int) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186880954576750554092538236272112392704384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK)) = N3.frac (911605991219) 1099511627776 := root129_rup_cert (911605991219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P06LogUp = N3.frac (911605991219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (911605991219 : Int) * 1099511627776 = (911605991219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P06LogArgument / pow2z q11EdgeS004G028082P06LogK)) = q11EdgeS004G028082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P06LogY_exact : logCoordinate q11EdgeS004G028082P06LogDown = q11EdgeS004G028082P06LogY := by
  have hBridge1 : q11EdgeS004G028082P06LogDown = N3.frac (455802995609) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((455802995609 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-93952818279 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P06LogDown - (1 : Rat)) = N3.frac (-93952818279) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((455802995609 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1005558809497 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P06LogDown + (1 : Rat)) = N3.frac (1005558809497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-93952818279 : Int) * 549755813888 * (1005558809497 : Int) = (-93952818279 : Int) * 549755813888 * (1005558809497 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P06LogDown - (1 : Rat)) / (q11EdgeS004G028082P06LogDown + (1 : Rat))) = N3.frac (-93952818279) (1005558809497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P06LogDown = ((q11EdgeS004G028082P06LogDown - (1 : Rat)) / (q11EdgeS004G028082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P06LogDown = N3.frac (-93952818279) (1005558809497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt23 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-93952818279 : Int) * 1005558809497 = (-93952818279 : Int) * 1005558809497 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P06LogDown = q11EdgeS004G028082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P06LogH0 : Rat := ((408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108 : Rat) / 406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865)
def q11EdgeS004G028082P06LogH1 : Rat := ((404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769 : Rat) / 1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955)
def q11EdgeS004G028082P06LogH2 : Rat := ((80103897584384391739932449761210398202684395130694618531954758023112090208 : Rat) / 398020627684044844168626598423552577160116451349111297008394696295157395665)
def q11EdgeS004G028082P06LogH3 : Rat := ((11323543004297066157530594163299099259688509590615 : Rat) / 78726442271238439540358313854879089175183799704237)
def q11EdgeS004G028082P06LogH4 : Rat := ((11202077901490364480019668 : Rat) / 100103703416345369801907891)
def q11EdgeS004G028082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P06LogP1 : Rat := ((8827132062566796521841 : Rat) / 1011148519357023937393009)
def q11EdgeS004G028082P06LogP2 : Rat := ((77918260449994747345466807029455055190029281 : Rat) / 1022421328197901812212445634478949210067322074081)
def q11EdgeS004G028082P06LogP3 : Rat := ((687794775077578981035717616988599849918698023553250713773746026321 : Rat) / 1033819812166350244593835320580656044571731042465224148073752457909499729)
def q11EdgeS004G028082P06LogP4 : Rat := ((6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961 : Rat) / 1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561)
def q11EdgeS004G028082P06LogP5 : Rat := ((53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201 : Rat) / 1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049)
def q11EdgeS004G028082P06LogP6 : Rat := ((473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041 : Rat) / 1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441)
theorem q11EdgeS004G028082P06LogH6_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 6 0 = q11EdgeS004G028082P06LogH6 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P06LogH5_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 5 1 = q11EdgeS004G028082P06LogH5 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8827132062566796521841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1011148519357023937393009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH6)) = q11EdgeS004G028082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 5 0 q11EdgeS004G028082P06LogH6 q11EdgeS004G028082P06LogH5 q11EdgeS004G028082P06LogH6_exact hBridge32
theorem q11EdgeS004G028082P06LogH4_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 4 2 = q11EdgeS004G028082P06LogH4 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH4 = N3.frac (11202077901490364480019668) (100103703416345369801907891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11122633712927263311323099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8827132062566796521841 : Int) * (1 : Int) * (11122633712927263311323099 : Int) = (8827132062566796521841 : Int) * 1011148519357023937393009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH5) = N3.frac (8827132062566796521841) (11122633712927263311323099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11122633712927263311323099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100103703416345369801907891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11122633712927263311323099 + (8827132062566796521841 : Int) * 9) * (100103703416345369801907891 : Int) = (11202077901490364480019668 : Int) * 9 * 11122633712927263311323099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH5)) = N3.frac (11202077901490364480019668) (100103703416345369801907891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100103703416345369801907891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100103703416345369801907891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11202077901490364480019668 : Int) * 100103703416345369801907891 = (11202077901490364480019668 : Int) * 100103703416345369801907891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH5)) = q11EdgeS004G028082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 4 1 q11EdgeS004G028082P06LogH5 q11EdgeS004G028082P06LogH4 q11EdgeS004G028082P06LogH5_exact hBridge32
theorem q11EdgeS004G028082P06LogH3_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 3 3 = q11EdgeS004G028082P06LogH3 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH3 = N3.frac (11323543004297066157530594163299099259688509590615) (78726442271238439540358313854879089175183799704237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P06LogH4 = N3.frac (11202077901490364480019668) (100103703416345369801907891) := rfl
  have hInt19 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100103703416345369801907891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11246634610176919934336901979268441310740542814891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8827132062566796521841 : Int) * (11202077901490364480019668 : Int) * (11246634610176919934336901979268441310740542814891 : Int) = (10986913445735174741956026290093992706852396532 : Int) * 1011148519357023937393009 * 100103703416345369801907891 := rfl
  have hBridge23 : ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH4) = N3.frac (10986913445735174741956026290093992706852396532) (11246634610176919934336901979268441310740542814891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11246634610176919934336901979268441310740542814891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78726442271238439540358313854879089175183799704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11246634610176919934336901979268441310740542814891 + (10986913445735174741956026290093992706852396532 : Int) * 7) * (78726442271238439540358313854879089175183799704237 : Int) = (11323543004297066157530594163299099259688509590615 : Int) * 7 * 11246634610176919934336901979268441310740542814891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH4)) = N3.frac (11323543004297066157530594163299099259688509590615) (78726442271238439540358313854879089175183799704237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78726442271238439540358313854879089175183799704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78726442271238439540358313854879089175183799704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11323543004297066157530594163299099259688509590615 : Int) * 78726442271238439540358313854879089175183799704237 = (11323543004297066157530594163299099259688509590615 : Int) * 78726442271238439540358313854879089175183799704237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH4)) = q11EdgeS004G028082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 3 2 q11EdgeS004G028082P06LogH4 q11EdgeS004G028082P06LogH3 q11EdgeS004G028082P06LogH4_exact hBridge32
theorem q11EdgeS004G028082P06LogH2_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 2 4 = q11EdgeS004G028082P06LogH2 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH2 = N3.frac (80103897584384391739932449761210398202684395130694618531954758023112090208) (398020627684044844168626598423552577160116451349111297008394696295157395665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P06LogH3 = N3.frac (11323543004297066157530594163299099259688509590615) (78726442271238439540358313854879089175183799704237) := rfl
  have hInt19 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78726442271238439540358313854879089175183799704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79604125536808968833725319684710515432023290269822259401678939259031479133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8827132062566796521841 : Int) * (11323543004297066157530594163299099259688509590615 : Int) * (79604125536808968833725319684710515432023290269822259401678939259031479133 : Int) = (99954409515084581241426015299976554132220972174471826055163752816122215 : Int) * 1011148519357023937393009 * 78726442271238439540358313854879089175183799704237 := rfl
  have hBridge23 : ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH3) = N3.frac (99954409515084581241426015299976554132220972174471826055163752816122215) (79604125536808968833725319684710515432023290269822259401678939259031479133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79604125536808968833725319684710515432023290269822259401678939259031479133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398020627684044844168626598423552577160116451349111297008394696295157395665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79604125536808968833725319684710515432023290269822259401678939259031479133 + (99954409515084581241426015299976554132220972174471826055163752816122215 : Int) * 5) * (398020627684044844168626598423552577160116451349111297008394696295157395665 : Int) = (80103897584384391739932449761210398202684395130694618531954758023112090208 : Int) * 5 * 79604125536808968833725319684710515432023290269822259401678939259031479133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH3)) = N3.frac (80103897584384391739932449761210398202684395130694618531954758023112090208) (398020627684044844168626598423552577160116451349111297008394696295157395665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398020627684044844168626598423552577160116451349111297008394696295157395665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398020627684044844168626598423552577160116451349111297008394696295157395665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80103897584384391739932449761210398202684395130694618531954758023112090208 : Int) * 398020627684044844168626598423552577160116451349111297008394696295157395665 = (80103897584384391739932449761210398202684395130694618531954758023112090208 : Int) * 398020627684044844168626598423552577160116451349111297008394696295157395665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH3)) = q11EdgeS004G028082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 2 3 q11EdgeS004G028082P06LogH3 q11EdgeS004G028082P06LogH2 q11EdgeS004G028082P06LogH3_exact hBridge32
theorem q11EdgeS004G028082P06LogH1_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 1 5 = q11EdgeS004G028082P06LogH1 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH1 = N3.frac (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769) (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P06LogH2 = N3.frac (80103897584384391739932449761210398202684395130694618531954758023112090208) (398020627684044844168626598423552577160116451349111297008394696295157395665) := rfl
  have hInt19 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398020627684044844168626598423552577160116451349111297008394696295157395665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402457968356275235770087142475096263328047481093232469572456310863679465745750368766248546017905985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8827132062566796521841 : Int) * (80103897584384391739932449761210398202684395130694618531954758023112090208 : Int) * (402457968356275235770087142475096263328047481093232469572456310863679465745750368766248546017905985 : Int) = (707087682703686425396662448034746672655647123424715260483801842481512726857143770716369834232928 : Int) * 1011148519357023937393009 * 398020627684044844168626598423552577160116451349111297008394696295157395665 := rfl
  have hBridge23 : ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH2) = N3.frac (707087682703686425396662448034746672655647123424715260483801842481512726857143770716369834232928) (402457968356275235770087142475096263328047481093232469572456310863679465745750368766248546017905985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402457968356275235770087142475096263328047481093232469572456310863679465745750368766248546017905985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402457968356275235770087142475096263328047481093232469572456310863679465745750368766248546017905985 + (707087682703686425396662448034746672655647123424715260483801842481512726857143770716369834232928 : Int) * 3) * (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 : Int) = (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769 : Int) * 3 * 402457968356275235770087142475096263328047481093232469572456310863679465745750368766248546017905985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH2)) = N3.frac (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769) (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769 : Int) * 1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 = (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769 : Int) * 1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH2)) = q11EdgeS004G028082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 1 4 q11EdgeS004G028082P06LogH2 q11EdgeS004G028082P06LogH1 q11EdgeS004G028082P06LogH2_exact hBridge32
theorem q11EdgeS004G028082P06LogH0_exact : hsum (q11EdgeS004G028082P06LogY ^ 2) 0 6 = q11EdgeS004G028082P06LogH0 := by
  have hBridge1 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt2 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge6 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge8 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P06LogH0 = N3.frac (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108) (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P06LogH1 = N3.frac (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769) (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955) := rfl
  have hInt19 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8827132062566796521841 : Int) * (404579231404386295046277129819200503346014422463506615353907716391124003926321800078397655520604769 : Int) * (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) = (1190424768459429884535165285382599770536483152972649908840572736226727589398009732463847627514830536779857111059345753243 : Int) * 1011148519357023937393009 * 1207373905068825707310261427425288789984142443279697408717368932591038397237251106298745638053717955 := rfl
  have hBridge23 : ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH1) = N3.frac (1190424768459429884535165285382599770536483152972649908840572736226727589398009732463847627514830536779857111059345753243) (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 + (1190424768459429884535165285382599770536483152972649908840572736226727589398009732463847627514830536779857111059345753243 : Int) * 1) * (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) = (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108 : Int) * 1 * 406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH1)) = N3.frac (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108) (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108 : Int) * 406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 = (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108 : Int) * 406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P06LogY ^ 2) * q11EdgeS004G028082P06LogH1)) = q11EdgeS004G028082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 0 5 q11EdgeS004G028082P06LogH1 q11EdgeS004G028082P06LogH0 q11EdgeS004G028082P06LogH1_exact hBridge32
theorem q11EdgeS004G028082P06LogP0_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P06LogP0 := by
  have hBridge1 : q11EdgeS004G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P06LogP1_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P06LogP1 := by
  have hBridge1 : q11EdgeS004G028082P06LogP1 = N3.frac (8827132062566796521841) (1011148519357023937393009) := rfl
  have hBridge2 : q11EdgeS004G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt4 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge8 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge10 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8827132062566796521841 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1 * 1011148519357023937393009 := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogP0 * (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8827132062566796521841 : Int) * 1011148519357023937393009 = (8827132062566796521841 : Int) * 1011148519357023937393009 := rfl
  have hBridge19 : (q11EdgeS004G028082P06LogP0 * (q11EdgeS004G028082P06LogY ^ 2)) = q11EdgeS004G028082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 0 q11EdgeS004G028082P06LogP0 q11EdgeS004G028082P06LogP1 q11EdgeS004G028082P06LogP0_exact hBridge19
theorem q11EdgeS004G028082P06LogP2_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P06LogP2 := by
  have hBridge1 : q11EdgeS004G028082P06LogP2 = N3.frac (77918260449994747345466807029455055190029281) (1022421328197901812212445634478949210067322074081) := rfl
  have hBridge2 : q11EdgeS004G028082P06LogP1 = N3.frac (8827132062566796521841) (1011148519357023937393009) := rfl
  have hBridge3 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt4 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge8 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge10 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge9.trans hBridge8
  have hInt11 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022421328197901812212445634478949210067322074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8827132062566796521841 : Int) * (8827132062566796521841 : Int) * (1022421328197901812212445634478949210067322074081 : Int) = (77918260449994747345466807029455055190029281 : Int) * 1011148519357023937393009 * 1011148519357023937393009 := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogP1 * (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (77918260449994747345466807029455055190029281) (1022421328197901812212445634478949210067322074081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022421328197901812212445634478949210067322074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022421328197901812212445634478949210067322074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77918260449994747345466807029455055190029281 : Int) * 1022421328197901812212445634478949210067322074081 = (77918260449994747345466807029455055190029281 : Int) * 1022421328197901812212445634478949210067322074081 := rfl
  have hBridge19 : (q11EdgeS004G028082P06LogP1 * (q11EdgeS004G028082P06LogY ^ 2)) = q11EdgeS004G028082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 1 q11EdgeS004G028082P06LogP1 q11EdgeS004G028082P06LogP2 q11EdgeS004G028082P06LogP1_exact hBridge19
theorem q11EdgeS004G028082P06LogP3_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P06LogP3 := by
  have hBridge1 : q11EdgeS004G028082P06LogP3 = N3.frac (687794775077578981035717616988599849918698023553250713773746026321) (1033819812166350244593835320580656044571731042465224148073752457909499729) := rfl
  have hBridge2 : q11EdgeS004G028082P06LogP2 = N3.frac (77918260449994747345466807029455055190029281) (1022421328197901812212445634478949210067322074081) := rfl
  have hBridge3 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt4 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge8 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge10 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge9.trans hBridge8
  have hInt11 : (1022421328197901812212445634478949210067322074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033819812166350244593835320580656044571731042465224148073752457909499729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77918260449994747345466807029455055190029281 : Int) * (8827132062566796521841 : Int) * (1033819812166350244593835320580656044571731042465224148073752457909499729 : Int) = (687794775077578981035717616988599849918698023553250713773746026321 : Int) * 1022421328197901812212445634478949210067322074081 * 1011148519357023937393009 := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogP2 * (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (687794775077578981035717616988599849918698023553250713773746026321) (1033819812166350244593835320580656044571731042465224148073752457909499729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033819812166350244593835320580656044571731042465224148073752457909499729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033819812166350244593835320580656044571731042465224148073752457909499729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (687794775077578981035717616988599849918698023553250713773746026321 : Int) * 1033819812166350244593835320580656044571731042465224148073752457909499729 = (687794775077578981035717616988599849918698023553250713773746026321 : Int) * 1033819812166350244593835320580656044571731042465224148073752457909499729 := rfl
  have hBridge19 : (q11EdgeS004G028082P06LogP2 * (q11EdgeS004G028082P06LogY ^ 2)) = q11EdgeS004G028082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 2 q11EdgeS004G028082P06LogP2 q11EdgeS004G028082P06LogP3 q11EdgeS004G028082P06LogP2_exact hBridge19
theorem q11EdgeS004G028082P06LogP4_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P06LogP4 := by
  have hBridge1 : q11EdgeS004G028082P06LogP4 = N3.frac (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961) (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561) := rfl
  have hBridge2 : q11EdgeS004G028082P06LogP3 = N3.frac (687794775077578981035717616988599849918698023553250713773746026321) (1033819812166350244593835320580656044571731042465224148073752457909499729) := rfl
  have hBridge3 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt4 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge8 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge10 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge9.trans hBridge8
  have hInt11 : (1033819812166350244593835320580656044571731042465224148073752457909499729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (687794775077578981035717616988599849918698023553250713773746026321 : Int) * (8827132062566796521841 : Int) * (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 : Int) = (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961 : Int) * 1033819812166350244593835320580656044571731042465224148073752457909499729 * 1011148519357023937393009 := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogP3 * (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961) (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961 : Int) * 1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 = (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961 : Int) * 1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 := rfl
  have hBridge19 : (q11EdgeS004G028082P06LogP3 * (q11EdgeS004G028082P06LogY ^ 2)) = q11EdgeS004G028082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 3 q11EdgeS004G028082P06LogP3 q11EdgeS004G028082P06LogP4 q11EdgeS004G028082P06LogP3_exact hBridge19
theorem q11EdgeS004G028082P06LogP5_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P06LogP5 := by
  have hBridge1 : q11EdgeS004G028082P06LogP5 = N3.frac (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201) (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049) := rfl
  have hBridge2 : q11EdgeS004G028082P06LogP4 = N3.frac (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961) (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561) := rfl
  have hBridge3 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt4 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge8 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge10 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge9.trans hBridge8
  have hInt11 : (1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6071255311553215647092057621492319268804314824485383186257802163399204883042037637376961 : Int) * (8827132062566796521841 : Int) * (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 : Int) = (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201 : Int) * 1045345372353961651350875694740509774878045405436967453434951456788777833105845113678567651994561 * 1011148519357023937393009 := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogP4 * (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201) (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201 : Int) * 1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 = (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201 : Int) * 1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 := rfl
  have hBridge19 : (q11EdgeS004G028082P06LogP4 * (q11EdgeS004G028082P06LogY ^ 2)) = q11EdgeS004G028082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 4 q11EdgeS004G028082P06LogP4 q11EdgeS004G028082P06LogP5 q11EdgeS004G028082P06LogP4_exact hBridge19
theorem q11EdgeS004G028082P06LogP6_exact : (q11EdgeS004G028082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P06LogP6 := by
  have hBridge1 : q11EdgeS004G028082P06LogP6 = N3.frac (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041) (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441) := rfl
  have hBridge2 : q11EdgeS004G028082P06LogP5 = N3.frac (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201) (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049) := rfl
  have hBridge3 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hInt4 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge8 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge10 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge9.trans hBridge8
  have hInt11 : (1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53591772420640355251443438348377108090200765640611418551143432846909108863371085003994072159478256713386705201 : Int) * (8827132062566796521841 : Int) * (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 : Int) = (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041 : Int) * 1056999425472425188319604793845731671742582316450560660020865700680452886178636133414348870964437609122803265149387424049 * 1011148519357023937393009 := rfl
  have hBridge15 : (q11EdgeS004G028082P06LogP5 * (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041) (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041 : Int) * 1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 = (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041 : Int) * 1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 := rfl
  have hBridge19 : (q11EdgeS004G028082P06LogP5 * (q11EdgeS004G028082P06LogY ^ 2)) = q11EdgeS004G028082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06LogY ^ 2) 5 q11EdgeS004G028082P06LogP5 q11EdgeS004G028082P06LogP6 q11EdgeS004G028082P06LogP5_exact hBridge19
def q11EdgeS004G028082P06LogPositive : QI := ⟨((278030022425 : Rat) / 549755813888), ((139015011213 : Rat) / 274877906944)⟩
theorem q11EdgeS004G028082P06LogPositive_exact : logPos q11EdgeS004G028082P06LogArgument q11EdgeS004G028082P06LogK = q11EdgeS004G028082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P06LogArgument q11EdgeS004G028082P06LogK q11EdgeS004G028082P06LogDown q11EdgeS004G028082P06LogUp q11EdgeS004G028082P06LogY q11EdgeS004G028082P06LogH0 q11EdgeS004G028082P06LogP6 q11EdgeS004G028082P06LogPositive
    q11EdgeS004G028082P06LogDown_exact q11EdgeS004G028082P06LogUp_exact q11EdgeS004G028082P06LogY_exact q11EdgeS004G028082P06LogH0_exact q11EdgeS004G028082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P06LogDown = N3.frac (455802995609) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P06LogUp = N3.frac (911605991219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P06LogY = N3.frac (-93952818279) (1005558809497) := rfl
  have hBridge7 : q11EdgeS004G028082P06LogH0 = N3.frac (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108) (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865) := rfl
  have hBridge8 : q11EdgeS004G028082P06LogP6 = N3.frac (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041) (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (455802995609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455802995608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1005558809497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005558809496 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-93952818279 : Int) * 1 < (0 : Int) * 1005558809497 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93952818278 rfl
  have hBridge16 : q11EdgeS004G028082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082P06LogY) = N3.frac (93952818279) (1005558809497) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-93952818279) (1005558809497))
  have hInt18 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-93952818279 : Int) * (408135203575343127387583010915989293391430674986438504016873867498201088768172921096988162948823310049059114193573504012108 : Int) * (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) = (-38345452614776883932517134625617615417514701822827167557305962022722411252436098414673934207744837225918525530757521052078860339722132 : Int) * 1005558809497 * 406944778806883697503047845630606693620894191833465854108033294761974361178774911364524315321308479512279257082514158258865 := rfl
  have hBridge22 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0) = N3.frac (-38345452614776883932517134625617615417514701822827167557305962022722411252436098414673934207744837225918525530757521052078860339722132) (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38345452614776883932517134625617615417514701822827167557305962022722411252436098414673934207744837225918525530757521052078860339722132 : Int) * (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) = (-76690905229553767865034269251235230835029403645654335114611924045444822504872196829347868415489674451837051061515042104157720679444264 : Int) * 1 * 409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) = N3.frac (-76690905229553767865034269251235230835029403645654335114611924045444822504872196829347868415489674451837051061515042104157720679444264) (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1074724567364212688480235401105722291925029521336136786721138493191342313399859570425428864492155945507564403230535801789483696081836812107954272839875269177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93952818279 : Int) * (473061652624017460618399828978960656340452828915740918036593515095112493758848117373703028283226290719576777850702946993537624795041 : Int) * (1074724567364212688480235401105722291925029521336136786721138493191342313399859570425428864492155945507564403230535801789483696081836812107954272839875269177 : Int) = (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * 1005558809497 * 1068783404027667701211978098839735962973082311030219295845400428644823597148142772267038940211240884492691748312920406108204313136358063051073441 := rfl
  have hBridge32 : ((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) = N3.frac (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439) (1074724567364212688480235401105722291925029521336136786721138493191342313399859570425428864492155945507564403230535801789483696081836812107954272839875269177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1005558809497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-93952818279 : Int) * (-93952818279 : Int) * (1011148519357023937393009 : Int) = (8827132062566796521841 : Int) * 1005558809497 * 1005558809497 := rfl
  have hBridge37 : (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) = N3.frac (8827132062566796521841) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082P06LogY ^ 2) = (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogY) := pow_two q11EdgeS004G028082P06LogY
  have hBridge39 : (q11EdgeS004G028082P06LogY ^ 2) = N3.frac (8827132062566796521841) (1011148519357023937393009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1011148519357023937393009 - (8827132062566796521841 : Int) * 1) * (1011148519357023937393009 : Int) = (1002321387294457140871168 : Int) * 1 * 1011148519357023937393009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2)) = N3.frac (1002321387294457140871168) (1011148519357023937393009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1074724567364212688480235401105722291925029521336136786721138493191342313399859570425428864492155945507564403230535801789483696081836812107954272839875269177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1011148519357023937393009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1065342428632464990900495190485025080324591485089230270090011860398274129725701700199075895570397376401382462182486703010757852801427447863911559609192546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1002321387294457140871168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * 1011148519357023937393009 * (1065342428632464990900495190485025080324591485089230270090011860398274129725701700199075895570397376401382462182486703010757852801427447863911559609192546304 : Int) = (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * 1074724567364212688480235401105722291925029521336136786721138493191342313399859570425428864492155945507564403230535801789483696081836812107954272839875269177 * (1002321387294457140871168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))) = N3.frac (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439) (1065342428632464990900495190485025080324591485089230270090011860398274129725701700199075895570397376401382462182486703010757852801427447863911559609192546304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1065342428632464990900495190485025080324591485089230270090011860398274129725701700199075895570397376401382462182486703010757852801427447863911559609192546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * (532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 : Int) = (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * 1 * 1065342428632464990900495190485025080324591485089230270090011860398274129725701700199075895570397376401382462182486703010757852801427447863911559609192546304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2)))) = N3.frac (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439) (532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G028082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G028082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((911605991219 : Int) * 549755813888 - (455802995609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G028082P06LogUp - q11EdgeS004G028082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (911605991218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (455802995609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (911605991218 : Int) = (1 : Int) * 1099511627776 * (455802995609 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082P06LogUp - q11EdgeS004G028082P06LogDown) / q11EdgeS004G028082P06LogDown) = N3.frac (1) (911605991218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76690905229553767865034269251235230835029403645654335114611924045444822504872196829347868415489674451837051061515042104157720679444264 : Int) * 532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 - (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * 409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905) * (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) = (-38434467261294146849197885901961206271360233543872773018578037520782100982287163411369635243604912595036859687644734392979734507929426950620669329959471749191 : Int) * 409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 * 532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) = N3.frac (-38434467261294146849197885901961206271360233543872773018578037520782100982287163411369635243604912595036859687644734392979734507929426950620669329959471749191) (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38434467261294146849197885901961206271360233543872773018578037520782100982287163411369635243604912595036859687644734392979734507929426950620669329959471749191 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520) * (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 : Int) = (9891038859431299337459817527819542128771992881780059868873684226294777355778046927462237936546993626745523294349996235363157860318450161340157774852330954526701561127829609 : Int) * 205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogK : Rat) * L2.lo)) = N3.frac (9891038859431299337459817527819542128771992881780059868873684226294777355778046927462237936546993626745523294349996235363157860318450161340157774852330954526701561127829609) (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76690905229553767865034269251235230835029403645654335114611924045444822504872196829347868415489674451837051061515042104157720679444264 : Int) * 532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 + (44445475483747735988403558095824968659445133791692083074936703995920947527187578819972783349605957035811621157195446171293609849717771693354439 : Int) * 409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905) * (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) = (-38434467261259923833075400145250135531626448318005000265558434616814399720210304281773700807913533551857663100727159444688694014377530871036386645755588831161 : Int) * 409206907308069966929702263181343500063265787784661863940274246704889424612165993456642766314203991694658744944900542474431339746440905 * 532671214316232495450247595242512540162295742544615135045005930199137064862850850099537947785198688200691231091243351505378926400713723931955779804596273152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) = N3.frac (-38434467261259923833075400145250135531626448318005000265558434616814399720210304281773700807913533551857663100727159444688694014377530871036386645755588831161) (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (911605991218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38434467261259923833075400145250135531626448318005000265558434616814399720210304281773700807913533551857663100727159444688694014377530871036386645755588831161 : Int) * 911605991218 + (1 : Int) * 205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520) * (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) = (-38434467261034959956699660765430247819449673245990421002903612345321039133091131693996995473434220825422530095338203933979093610934287156424107782476018542521 : Int) * 205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 * 911605991218 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogUp - q11EdgeS004G028082P06LogDown) / q11EdgeS004G028082P06LogDown)) = N3.frac (-38434467261034959956699660765430247819449673245990421002903612345321039133091131693996995473434220825422530095338203933979093610934287156424107782476018542521) (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38434467261034959956699660765430247819449673245990421002903612345321039133091131693996995473434220825422530095338203933979093610934287156424107782476018542521 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520) * (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 : Int) = (9891038859456017325731845836119818690762626428804855338504584517388674095374257311878752098624219249580935482136463973892163580549055142240553400362330038082285798724796311 : Int) * 205078417511749510748345324168367327962483860879676826992327283126667769972197577288322109897301494957266123970128690329570886664274783713802975224769565163520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogUp - q11EdgeS004G028082P06LogDown) / q11EdgeS004G028082P06LogDown)) + ((q11EdgeS004G028082P06LogK : Rat) * L2.hi)) = N3.frac (9891038859456017325731845836119818690762626428804855338504584517388674095374257311878752098624219249580935482136463973892163580549055142240553400362330038082285798724796311) (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (556060044850 : Int) * 19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 ≤ (9891038859431299337459817527819542128771992881780059868873684226294777355778046927462237936546993626745523294349996235363157860318450161340157774852330954526701561127829609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5034831327155727760839086680325738023397071788526217075777068038642376650765217830807768650952656983646330156124301500507140964590108910703002411378269131820299805559619584 rfl
  have hInt115 : (9891038859431299337459817527819542128771992881780059868873684226294777355778046927462237936546993626745523294349996235363157860318450161340157774852330954526701561127829609 : Int) * 1099511627776 < ((556060044850 : Int)+1) * 19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14522970635863596613202024709632388804079797878496185400755608956317241915003746678042530220784012075846365077233003103982270071355285959464059892619682868179700194440380415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogK : Rat) * L2.lo))) = N3.frac (556060044850) 1099511627776 := root129_rdn_cert (556060044850 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((556060044852 : Int)-1) * 19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 < (9891038859456017325731845836119818690762626428804855338504584517388674095374257311878752098624219249580935482136463973892163580549055142240553400362330038082285798724796311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12654744884462326135186629755670073350665710768845367568247030855971230815752443643244503760995479053162164418103628137585466571692098367424742631848975986749096961649934335 rfl
  have hInt119 : (9891038859456017325731845836119818690762626428804855338504584517388674095374257311878752098624219249580935482136463973892163580549055142240553400362330038082285798724796311 : Int) * 1099511627776 ≤ (556060044852 : Int) * 19557801963019324374041111389958126827476869667022402476532676994959618565768964508850298871736669059492695233357304604489411035945394870167062303997952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6903057078556998238854481634288053476811158898177034908285646138988387750016520865605795110741190006330530815253676466903944464253296502742319672148976013250903038350065664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogUp - q11EdgeS004G028082P06LogDown) / q11EdgeS004G028082P06LogDown)) + ((q11EdgeS004G028082P06LogK : Rat) * L2.hi))) = N3.frac (556060044852) 1099511627776 := root129_rup_cert (556060044852 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082P06LogPositive.lo = N3.frac (278030022425) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G028082P06LogPositive.hi = N3.frac (139015011213) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (556060044850 : Int) * 549755813888 = (278030022425 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogK : Rat) * L2.lo))) = q11EdgeS004G028082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (556060044852 : Int) * 274877906944 = (139015011213 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082P06LogY * q11EdgeS004G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P06LogY) * q11EdgeS004G028082P06LogP6) / ((1 : Rat) - (q11EdgeS004G028082P06LogY ^ 2))))) + ((q11EdgeS004G028082P06LogUp - q11EdgeS004G028082P06LogDown) / q11EdgeS004G028082P06LogDown)) + ((q11EdgeS004G028082P06LogK : Rat) * L2.hi))) = q11EdgeS004G028082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082P06LogValue : QI := ⟨((278030022425 : Rat) / 549755813888), ((139015011213 : Rat) / 274877906944)⟩
theorem q11EdgeS004G028082P06LogValue_exact : logI q11EdgeS004G028082P06LogArgument = q11EdgeS004G028082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P06LogArgument q11EdgeS004G028082P06LogK q11EdgeS004G028082P06LogPositive q11EdgeS004G028082P06LogValue q11EdgeS004G028082P06LogK_exact q11EdgeS004G028082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P06LogArgument = N3.frac (62806662854650456350707146845736919102811841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (62806662854650456350707146845736919102811841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62806662854650456350707146845736919102811840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P06LogPositive.lo = N3.frac (278030022425) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G028082P06LogPositive.hi = N3.frac (139015011213) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G028082P06LogValue.lo = N3.frac (278030022425) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G028082P06LogValue.hi = N3.frac (139015011213) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (278030022425 : Int) * 549755813888 = (278030022425 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G028082P06LogPositive.lo = q11EdgeS004G028082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (139015011213 : Int) * 274877906944 = (139015011213 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G028082P06LogPositive.hi = q11EdgeS004G028082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P06AtanMagnitude : Rat := ((5704234061110586426721 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082P06AtanReduced : Rat := ((5501670349150000000000 : Rat) / 5704234061110586426721)
def q11EdgeS004G028082P06AtanRatio : Rat := ((4893979213268240719837 : Rat) / 39321947291892345706884)
def q11EdgeS004G028082P06AtanDown : Rat := ((136844368645 : Rat) / 1099511627776)
def q11EdgeS004G028082P06AtanUp : Rat := ((68422184323 : Rat) / 549755813888)
def q11EdgeS004G028082P06AtanIndex : Nat := 3
theorem q11EdgeS004G028082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P06AtanArgument = q11EdgeS004G028082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P06AtanArgument = N3.frac (5704234061110586426721) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (5704234061110586426721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5704234061110586426721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P06AtanMagnitude = N3.frac (5704234061110586426721) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5704234061110586426721 : Int) * 5501670349150000000000 = (5704234061110586426721 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P06AtanArgument = q11EdgeS004G028082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P06AtanMagnitude = q11EdgeS004G028082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P06AtanMagnitude = N3.frac (5704234061110586426721) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (5704234061110586426721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202563711960586426720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5704234061110586426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5704234061110586426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (5704234061110586426721 : Int) = (5501670349150000000000 : Int) * 1 * (5704234061110586426721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P06AtanMagnitude) = N3.frac (5501670349150000000000) (5704234061110586426721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P06AtanReduced = N3.frac (5501670349150000000000) (5704234061110586426721) := rfl
  have hInt14 : (5704234061110586426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5704234061110586426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 5704234061110586426721 = (5501670349150000000000 : Int) * 5704234061110586426721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P06AtanMagnitude) = q11EdgeS004G028082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P06AtanIndex_exact : atIdx q11EdgeS004G028082P06AtanReduced = q11EdgeS004G028082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P06AtanReduced = N3.frac (5501670349150000000000) (5704234061110586426721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5704234061110586426721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5704234061110586426720 rfl
  have hInt12 : (1 : Int) * 5704234061110586426721 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38309128732089413573279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5704234061110586426721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5704234061110586426720 rfl
  have hInt24 : (3 : Int) * 5704234061110586426721 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26900660609868240719837 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5704234061110586426721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5704234061110586426720 rfl
  have hInt36 : (5 : Int) * 5704234061110586426721 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15492192487647067866395 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P06AtanIndex]
theorem q11EdgeS004G028082P06AtanRatio_exact : (q11EdgeS004G028082P06AtanReduced - (q11EdgeS004G028082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P06AtanReduced * ((q11EdgeS004G028082P06AtanIndex : Rat) / 4)) = q11EdgeS004G028082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P06AtanReduced = N3.frac (5501670349150000000000) (5704234061110586426721) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5704234061110586426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22816936244442345706884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (3 : Int) * 5704234061110586426721) * (22816936244442345706884 : Int) = (4893979213268240719837 : Int) * 5704234061110586426721 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P06AtanReduced - ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4893979213268240719837) (22816936244442345706884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5704234061110586426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1901411353703528808907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (3 : Int) * (1901411353703528808907 : Int) = (1375417587287500000000 : Int) * 5704234061110586426721 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P06AtanReduced * ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (1901411353703528808907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1901411353703528808907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1901411353703528808907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1901411353703528808907 + (1375417587287500000000 : Int) * 1) * (1901411353703528808907 : Int) = (3276828940991028808907 : Int) * 1 * 1901411353703528808907 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P06AtanReduced * ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3276828940991028808907) (1901411353703528808907) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22816936244442345706884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1901411353703528808907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39321947291892345706884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3276828940991028808907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4893979213268240719837 : Int) * 1901411353703528808907 * (39321947291892345706884 : Int) = (4893979213268240719837 : Int) * 22816936244442345706884 * (3276828940991028808907 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P06AtanReduced - ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P06AtanReduced * ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4893979213268240719837) (39321947291892345706884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P06AtanRatio = N3.frac (4893979213268240719837) (39321947291892345706884) := rfl
  have hInt35 : (39321947291892345706884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39321947291892345706884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4893979213268240719837 : Int) * 39321947291892345706884 = (4893979213268240719837 : Int) * 39321947291892345706884 := rfl
  have hBridge38 : ((q11EdgeS004G028082P06AtanReduced - ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P06AtanReduced * ((q11EdgeS004G028082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P06AtanDown_exact : rdn q11EdgeS004G028082P06AtanRatio = q11EdgeS004G028082P06AtanDown := by
  have hBridge1 : q11EdgeS004G028082P06AtanRatio = N3.frac (4893979213268240719837) (39321947291892345706884) := rfl
  have hInt2 : 0 < (39321947291892345706884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136844368645 : Int) * 39321947291892345706884 ≤ (4893979213268240719837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31495635225168633140332 rfl
  have hInt4 : (4893979213268240719837 : Int) * 1099511627776 < ((136844368645 : Int)+1) * 39321947291892345706884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7826312066723712566551 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P06AtanRatio) = N3.frac (136844368645) 1099511627776 := root129_rdn_cert (136844368645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136844368645 : Int) * 1099511627776 = (136844368645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P06AtanRatio) = q11EdgeS004G028082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P06AtanUp_exact : rup q11EdgeS004G028082P06AtanRatio = q11EdgeS004G028082P06AtanUp := by
  have hBridge1 : q11EdgeS004G028082P06AtanRatio = N3.frac (4893979213268240719837) (39321947291892345706884) := rfl
  have hInt2 : 0 < (39321947291892345706884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136844368646 : Int)-1) * 39321947291892345706884 < (4893979213268240719837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31495635225168633140331 rfl
  have hInt4 : (4893979213268240719837 : Int) * 1099511627776 ≤ (136844368646 : Int) * 39321947291892345706884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7826312066723712566552 rfl
  have hBridge5 : (rup q11EdgeS004G028082P06AtanRatio) = N3.frac (136844368646) 1099511627776 := root129_rup_cert (136844368646 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P06AtanUp = N3.frac (68422184323) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136844368646 : Int) * 549755813888 = (68422184323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P06AtanRatio) = q11EdgeS004G028082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P06AtanH0 : Rat := ((1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G028082P06AtanH1 : Rat := ((488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G028082P06AtanH2 : Rat := ((1211038690101509452311845247832635368120170765670675857774537158034538534893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G028082P06AtanH3 : Rat := ((142967566724252492052060817154187476423733695733199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G028082P06AtanH4 : Rat := ((13129646584692282989543711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P06AtanP1 : Rat := ((18726381229848659136025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082P06AtanP2 : Rat := ((350677353965628179471076057678608699452800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082P06AtanP3 : Rat := ((6566917819034933791480604953280336312855619321481130793679080015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082P06AtanP4 : Rat := ((122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082P06AtanP5 : Rat := ((2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082P06AtanP6 : Rat := ((43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082P06AtanH6_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 6 0 = q11EdgeS004G028082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P06AtanH5_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 5 1 = q11EdgeS004G028082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18726381229848659136025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH6)) = q11EdgeS004G028082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P06AtanDown ^ 2) 5 0 q11EdgeS004G028082P06AtanH6 q11EdgeS004G028082P06AtanH5 q11EdgeS004G028082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a9916d1107a1557c : q11EdgeS004G028082P06AtanH4 = N3.frac (13129646584692282989543711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanH4_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 4 2 = q11EdgeS004G028082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH4 = N3.frac (13129646584692282989543711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9916d1107a1557c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18726381229848659136025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18726381229848659136025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH5) = N3.frac (-18726381229848659136025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18726381229848659136025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13129646584692282989543711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH5)) = N3.frac (13129646584692282989543711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13129646584692282989543711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13129646584692282989543711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH5)) = q11EdgeS004G028082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P06AtanDown ^ 2) 4 1 q11EdgeS004G028082P06AtanH5 q11EdgeS004G028082P06AtanH4 q11EdgeS004G028082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d51bdc6db6af9d01 : q11EdgeS004G028082P06AtanH3 = N3.frac (142967566724252492052060817154187476423733695733199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanH3_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 3 3 = q11EdgeS004G028082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH3 = N3.frac (142967566724252492052060817154187476423733695733199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51bdc6db6af9d01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P06AtanH4 = N3.frac (13129646584692282989543711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9916d1107a1557c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18726381229848659136025 : Int) * (13129646584692282989543711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-245870767358128121443425897817791788886232288775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH4) = N3.frac (-245870767358128121443425897817791788886232288775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-245870767358128121443425897817791788886232288775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142967566724252492052060817154187476423733695733199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH4)) = N3.frac (142967566724252492052060817154187476423733695733199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142967566724252492052060817154187476423733695733199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142967566724252492052060817154187476423733695733199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH4)) = q11EdgeS004G028082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P06AtanDown ^ 2) 3 2 q11EdgeS004G028082P06AtanH4 q11EdgeS004G028082P06AtanH3 q11EdgeS004G028082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e66adc0031c93cc4 : q11EdgeS004G028082P06AtanH2 = N3.frac (1211038690101509452311845247832635368120170765670675857774537158034538534893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanH2_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 2 4 = q11EdgeS004G028082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH2 = N3.frac (1211038690101509452311845247832635368120170765670675857774537158034538534893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e66adc0031c93cc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P06AtanH3 = N3.frac (142967566724252492052060817154187476423733695733199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51bdc6db6af9d01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18726381229848659136025 : Int) * (142967566724252492052060817154187476423733695733199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2677265157982177617875984036441432669655114972825616040747187892249393975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH3) = N3.frac (-2677265157982177617875984036441432669655114972825616040747187892249393975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2677265157982177617875984036441432669655114972825616040747187892249393975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211038690101509452311845247832635368120170765670675857774537158034538534893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH3)) = N3.frac (1211038690101509452311845247832635368120170765670675857774537158034538534893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211038690101509452311845247832635368120170765670675857774537158034538534893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211038690101509452311845247832635368120170765670675857774537158034538534893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH3)) = q11EdgeS004G028082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P06AtanDown ^ 2) 2 3 q11EdgeS004G028082P06AtanH3 q11EdgeS004G028082P06AtanH2 q11EdgeS004G028082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5eda1b4639a09987 : q11EdgeS004G028082P06AtanH1 = N3.frac (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanH1_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 1 5 = q11EdgeS004G028082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH1 = N3.frac (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5eda1b4639a09987
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P06AtanH2 = N3.frac (1211038690101509452311845247832635368120170765670675857774537158034538534893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e66adc0031c93cc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18726381229848659136025 : Int) * (1211038690101509452311845247832635368120170765670675857774537158034538534893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4535674438987482752154600846942651483613243435567524785828420970703550687455857416725772539164065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH2) = N3.frac (-4535674438987482752154600846942651483613243435567524785828420970703550687455857416725772539164065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4535674438987482752154600846942651483613243435567524785828420970703550687455857416725772539164065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH2)) = N3.frac (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH2)) = q11EdgeS004G028082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P06AtanDown ^ 2) 1 4 q11EdgeS004G028082P06AtanH2 q11EdgeS004G028082P06AtanH1 q11EdgeS004G028082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7eb347ee9bb750ac : q11EdgeS004G028082P06AtanH0 = N3.frac (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanH0_exact : hsum (-q11EdgeS004G028082P06AtanDown ^ 2) 0 6 = q11EdgeS004G028082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge8 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (-18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P06AtanH0 = N3.frac (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7eb347ee9bb750ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P06AtanH1 = N3.frac (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5eda1b4639a09987
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18726381229848659136025 : Int) * (488877330858742746281095413278223886989611501228819265071938190436229205967872109638578469543184991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-9154903272291672827727003395147979367004965931492992454059971647360056448346147246804071944770617699308620089888807400775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH1) = N3.frac (-9154903272291672827727003395147979367004965931492992454059971647360056448346147246804071944770617699308620089888807400775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-9154903272291672827727003395147979367004965931492992454059971647360056448346147246804071944770617699308620089888807400775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH1)) = N3.frac (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P06AtanDown ^ 2)) * q11EdgeS004G028082P06AtanH1)) = q11EdgeS004G028082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P06AtanDown ^ 2) 0 5 q11EdgeS004G028082P06AtanH1 q11EdgeS004G028082P06AtanH0 q11EdgeS004G028082P06AtanH1_exact hBridge33
theorem q11EdgeS004G028082P06AtanP0_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddf9dff2847d7fa8 : q11EdgeS004G028082P06AtanP1 = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanP1_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP1 = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddf9dff2847d7fa8
  have hBridge2 : q11EdgeS004G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge10 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18726381229848659136025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06AtanP0 * (q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18726381229848659136025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18726381229848659136025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P06AtanP0 * (q11EdgeS004G028082P06AtanDown ^ 2)) = q11EdgeS004G028082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06AtanDown ^ 2) 0 q11EdgeS004G028082P06AtanP0 q11EdgeS004G028082P06AtanP1 q11EdgeS004G028082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_159de1f25a9d3c2a : q11EdgeS004G028082P06AtanP2 = N3.frac (350677353965628179471076057678608699452800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanP2_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP2 = N3.frac (350677353965628179471076057678608699452800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_159de1f25a9d3c2a
  have hBridge2 : q11EdgeS004G028082P06AtanP1 = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddf9dff2847d7fa8
  have hBridge3 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge10 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18726381229848659136025 : Int) * (18726381229848659136025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (350677353965628179471076057678608699452800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06AtanP1 * (q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (350677353965628179471076057678608699452800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350677353965628179471076057678608699452800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (350677353965628179471076057678608699452800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P06AtanP1 * (q11EdgeS004G028082P06AtanDown ^ 2)) = q11EdgeS004G028082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06AtanDown ^ 2) 1 q11EdgeS004G028082P06AtanP1 q11EdgeS004G028082P06AtanP2 q11EdgeS004G028082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63f500052fb8b1e6 : q11EdgeS004G028082P06AtanP3 = N3.frac (6566917819034933791480604953280336312855619321481130793679080015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanP3_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP3 = N3.frac (6566917819034933791480604953280336312855619321481130793679080015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63f500052fb8b1e6
  have hBridge2 : q11EdgeS004G028082P06AtanP2 = N3.frac (350677353965628179471076057678608699452800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_159de1f25a9d3c2a
  have hBridge3 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge10 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350677353965628179471076057678608699452800625 : Int) * (18726381229848659136025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6566917819034933791480604953280336312855619321481130793679080015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06AtanP2 * (q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (6566917819034933791480604953280336312855619321481130793679080015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6566917819034933791480604953280336312855619321481130793679080015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6566917819034933791480604953280336312855619321481130793679080015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P06AtanP2 * (q11EdgeS004G028082P06AtanDown ^ 2)) = q11EdgeS004G028082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06AtanDown ^ 2) 2 q11EdgeS004G028082P06AtanP2 q11EdgeS004G028082P06AtanP3 q11EdgeS004G028082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_680654b1b028e950 : q11EdgeS004G028082P06AtanP4 = N3.frac (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanP4_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP4 = N3.frac (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_680654b1b028e950
  have hBridge2 : q11EdgeS004G028082P06AtanP3 = N3.frac (6566917819034933791480604953280336312855619321481130793679080015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63f500052fb8b1e6
  have hBridge3 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge10 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6566917819034933791480604953280336312855619321481130793679080015625 : Int) * (18726381229848659136025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06AtanP3 * (q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P06AtanP3 * (q11EdgeS004G028082P06AtanDown ^ 2)) = q11EdgeS004G028082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06AtanDown ^ 2) 3 q11EdgeS004G028082P06AtanP3 q11EdgeS004G028082P06AtanP4 q11EdgeS004G028082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_958bde7182bb7309 : q11EdgeS004G028082P06AtanP5 = N3.frac (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanP5_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP5 = N3.frac (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_958bde7182bb7309
  have hBridge2 : q11EdgeS004G028082P06AtanP4 = N3.frac (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_680654b1b028e950
  have hBridge3 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge10 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122974606584334477850689564925444319609061766753843448166380269037292737280302156000390625 : Int) * (18726381229848659136025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06AtanP4 * (q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P06AtanP4 * (q11EdgeS004G028082P06AtanDown ^ 2)) = q11EdgeS004G028082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06AtanDown ^ 2) 4 q11EdgeS004G028082P06AtanP4 q11EdgeS004G028082P06AtanP5 q11EdgeS004G028082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cbc5f39097989b48 : q11EdgeS004G028082P06AtanP6 = N3.frac (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanP6_exact : (q11EdgeS004G028082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P06AtanP6 = N3.frac (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cbc5f39097989b48
  have hBridge2 : q11EdgeS004G028082P06AtanP5 = N3.frac (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_958bde7182bb7309
  have hBridge3 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136844368645 : Int) * (136844368645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18726381229848659136025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P06AtanDown ^ 2) = (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanDown) := pow_two q11EdgeS004G028082P06AtanDown
  have hBridge10 : (q11EdgeS004G028082P06AtanDown ^ 2) = N3.frac (18726381229848659136025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2302869364488904494857544907598402996331921607059420536081714788544915765956674718499253252629814402375009765625 : Int) * (18726381229848659136025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P06AtanP5 * (q11EdgeS004G028082P06AtanDown ^ 2)) = N3.frac (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P06AtanP5 * (q11EdgeS004G028082P06AtanDown ^ 2)) = q11EdgeS004G028082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P06AtanDown ^ 2) 5 q11EdgeS004G028082P06AtanP5 q11EdgeS004G028082P06AtanP6 q11EdgeS004G028082P06AtanP5_exact hBridge19
def q11EdgeS004G028082P06AtanSeries : QI := ⟨((3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055 : Rat) / (9009 * 2 ^ 520)), ((3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G028082P06AtanShifted : QI := ⟨((11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G028082P06AtanPositive : QI := ⟨((11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G028082P06AtanValue : QI := ⟨((110428448547 : Rat) / 137438953472), ((883427588379 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a123fd0c26a86042 : q11EdgeS004G028082P06AtanSeries.lo = N3.frac (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9742bbfa60183b2b : q11EdgeS004G028082P06AtanSeries.hi = N3.frac (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanSeries_exact : atser q11EdgeS004G028082P06AtanRatio = q11EdgeS004G028082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P06AtanRatio q11EdgeS004G028082P06AtanDown q11EdgeS004G028082P06AtanUp q11EdgeS004G028082P06AtanH0 q11EdgeS004G028082P06AtanP6 q11EdgeS004G028082P06AtanSeries
    q11EdgeS004G028082P06AtanDown_exact q11EdgeS004G028082P06AtanUp_exact q11EdgeS004G028082P06AtanH0_exact q11EdgeS004G028082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P06AtanDown = N3.frac (136844368645) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P06AtanUp = N3.frac (68422184323) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082P06AtanH0 = N3.frac (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7eb347ee9bb750ac
  have hBridge7 : q11EdgeS004G028082P06AtanP6 = N3.frac (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cbc5f39097989b48
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136844368645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136844368645 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (136844368645 : Int) * (1780344262241935979803824982802939249543481148499158901937586962435308745609324800631540157878364899485772278087225205508793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (243630086537246041398763900727746204054067782241826889249180555069243156948554968167163610178828467375059392555089701487781154080995485 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanH0) = N3.frac (243630086537246041398763900727746204054067782241826889249180555069243156948554968167163610178828467375059392555089701487781154080995485) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136844368645 : Int) * (43124409641958531436519650490979816457622551780473866449672818399327465234244224456606467834747687660373725243567366948871250244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) = N3.frac (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) / (13 : Rat)) = N3.frac (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((243630086537246041398763900727746204054067782241826889249180555069243156948554968167163610178828467375059392555089701487781154080995485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanH0) - ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) / (13 : Rat))) = N3.frac (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((243630086537246041398763900727746204054067782241826889249180555069243156948554968167163610178828467375059392555089701487781154080995485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5901332610642165735701916467574197250581338496112766893227524500673706472588337929501980290069547510757499615702675177643326235051225938720703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3828899126651791270617549296881708191924333980077590297955135708438508393452769409660864500970101729323149544599731074611883672508050241811200562574079396265305 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanH0) + ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) / (13 : Rat))) = N3.frac (3828899126651791270617549296881708191924333980077590297955135708438508393452769409660864500970101729323149544599731074611883672508050241811200562574079396265305) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68422184323 : Int) * 1099511627776 - (136844368645 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082P06AtanUp - q11EdgeS004G028082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3828899126651791270617549296881708191924333980077590297955135708438508393452769409660864500970101729323149544599731074611883672508050241811200562574079396265305 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanH0) + ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P06AtanUp - q11EdgeS004G028082P06AtanDown)) = N3.frac (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P06AtanSeries.lo = N3.frac (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a123fd0c26a86042
  have hBridge52 : q11EdgeS004G028082P06AtanSeries.hi = N3.frac (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9742bbfa60183b2b
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanH0) - ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) / (13 : Rat))) = q11EdgeS004G028082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanH0) + ((q11EdgeS004G028082P06AtanDown * q11EdgeS004G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P06AtanUp - q11EdgeS004G028082P06AtanDown)) = q11EdgeS004G028082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_601491d0772035d1 : q11EdgeS004G028082P06AtanShifted.lo = N3.frac (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24ac4f0676264f41 : q11EdgeS004G028082P06AtanShifted.hi = N3.frac (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanShifted_exact : atanS q11EdgeS004G028082P06AtanReduced = q11EdgeS004G028082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P06AtanReduced q11EdgeS004G028082P06AtanRatio q11EdgeS004G028082P06AtanIndex q11EdgeS004G028082P06AtanSeries q11EdgeS004G028082P06AtanShifted
    q11EdgeS004G028082P06AtanIndex_exact q11EdgeS004G028082P06AtanRatio_exact q11EdgeS004G028082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P06AtanSeries.lo = N3.frac (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a123fd0c26a86042
  have hBridge9 : q11EdgeS004G028082P06AtanSeries.hi = N3.frac (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9742bbfa60183b2b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3828899126643612023619199255172025335700276142688284562799523413524495044494835652489857064599811984641113151749821180144519764711836591649419563423012501734055 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P06AtanSeries.lo) = N3.frac (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3828899126679915103307346070894225001367540615326079418622404433536598538502034383655891769441765567005648543767909955434356424773715332624095270736403764460889 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P06AtanSeries.hi) = N3.frac (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P06AtanShifted.lo = N3.frac (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_601491d0772035d1
  have hBridge21 : q11EdgeS004G028082P06AtanShifted.hi = N3.frac (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24ac4f0676264f41
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P06AtanSeries.lo) = q11EdgeS004G028082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P06AtanSeries.hi) = q11EdgeS004G028082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b2e28a4922ad3789 : q11EdgeS004G028082P06AtanPositive.lo = N3.frac (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e6e64ac54cfa816 : q11EdgeS004G028082P06AtanPositive.hi = N3.frac (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P06AtanPositive_exact : atanP q11EdgeS004G028082P06AtanMagnitude = q11EdgeS004G028082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P06AtanMagnitude q11EdgeS004G028082P06AtanReduced q11EdgeS004G028082P06AtanShifted q11EdgeS004G028082P06AtanPositive
    q11EdgeS004G028082P06AtanReduced_exact q11EdgeS004G028082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P06AtanMagnitude = N3.frac (5704234061110586426721) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (5704234061110586426721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202563711960586426720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P06AtanShifted.lo = N3.frac (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_601491d0772035d1
  have hBridge24 : q11EdgeS004G028082P06AtanShifted.hi = N3.frac (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24ac4f0676264f41
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11314177501424211201350859630722438645897951108061198345676729449320354427215746905195285214893054035902708297268398242032035170700088757034402673887077992392521801823620576301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P06AtanShifted.hi) = N3.frac (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11314177501406900543983597125771792246815576323216200466853415168180218178997298222497065923152842394566590809399398619051568379882569728132490021247528743530785628331934075859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P06AtanShifted.lo) = N3.frac (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P06AtanPositive.lo = N3.frac (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e28a4922ad3789
  have hBridge46 : q11EdgeS004G028082P06AtanPositive.hi = N3.frac (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6e64ac54cfa816
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P06AtanShifted.hi) = q11EdgeS004G028082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P06AtanShifted.lo) = q11EdgeS004G028082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P06AtanValue_exact : atanI q11EdgeS004G028082P06AtanArgument = q11EdgeS004G028082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P06AtanArgument q11EdgeS004G028082P06AtanMagnitude q11EdgeS004G028082P06AtanPositive q11EdgeS004G028082P06AtanValue
    q11EdgeS004G028082P06AtanMagnitude_exact q11EdgeS004G028082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P06AtanArgument = N3.frac (5704234061110586426721) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (5704234061110586426721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5704234061110586426721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P06AtanPositive.lo = N3.frac (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e28a4922ad3789
  have hBridge10 : q11EdgeS004G028082P06AtanPositive.hi = N3.frac (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6e64ac54cfa816
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (883427588376 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10655273283181254018267265006344367595658768317652968155833064255706043077968257576134238674958178420111328436202060030499918132253827049568384323080318955343018649228970819584 rfl
  have hInt13 : (11847195477036285728622108997142959811031481705870728212211052877352262726968954747413320732806833315583968528729454852378194044759643338372701098091536951750963117908525435859 : Int) * 1099511627776 < ((883427588376 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4089714710086917035207147983015552785501095778748017188394421711882991607936598956337451455923856855774840632450534309361100999857113703440334029446025236656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P06AtanPositive.lo) = N3.frac (883427588376) 1099511627776 := root129_rdn_cert (883427588376 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((883427588379 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198566437457744132774232251559622061446454854254684900560529660825478760520655277615660340821809577382604675007484142653896602158682624819701520709841275177612876039151681535 rfl
  have hInt17 : (11847195477053596386063096442059947065381228555662525692940166478974403901908540859949485197976569239582444467252864651738091680920425338973918846391640904377742883162843657261 : Int) * 1099511627776 ≤ (883427588379 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14546421555810426920700180737800298319713409242146300443666956306763555925384201254856029790060225698503564393645110197207122529952258128189016831816502916822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G028082P06AtanPositive.hi) = N3.frac (883427588379) 1099511627776 := root129_rup_cert (883427588379 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P06AtanValue.lo = N3.frac (110428448547) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G028082P06AtanValue.hi = N3.frac (883427588379) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (883427588376 : Int) * 137438953472 = (110428448547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P06AtanPositive.lo) = q11EdgeS004G028082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (883427588379 : Int) * 1099511627776 = (883427588379 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P06AtanPositive.hi) = q11EdgeS004G028082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P06 : EV := ⟨⟨((3542275227 : Rat) / 137438953472), ((28338201821 : Rat) / 1099511627776)⟩, ⟨((278030022425 : Rat) / 1099511627776), ((139015011213 : Rat) / 549755813888)⟩, ⟨((110428448547 : Rat) / 137438953472), ((883427588379 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082P06AtU_exact : edge q11EdgeS004G028082P06U q11EdgeS004G028082Y = q11EdgeS004G028082P06 := by
  refine q11Edge082_exact q11EdgeS004G028082P06U q11EdgeS004G028082Y q11EdgeS004G028082P06LogArgument q11EdgeS004G028082P06AtanArgument q11EdgeS004G028082P06LogValue q11EdgeS004G028082P06AtanValue q11EdgeS004G028082P06
    q11EdgeS004G028082P06LogArgument_exact q11EdgeS004G028082P06AtanArgument_exact q11EdgeS004G028082P06LogValue_exact q11EdgeS004G028082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P06U = N3.frac (5704234061110586426721) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (5704234061110586426721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5704234061110586426721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P06LogValue.lo = N3.frac (278030022425) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G028082P06LogValue.hi = N3.frac (139015011213) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (278030022425 : Int) * (1099511627776 : Int) = (278030022425 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) = N3.frac (278030022425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (139015011213 : Int) * (549755813888 : Int) = (139015011213 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) = N3.frac (139015011213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P06AtanValue.lo = N3.frac (110428448547) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G028082P06AtanValue.hi = N3.frac (883427588379) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((278030022425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-821481605351 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) - (1 : Rat)) = N3.frac (-821481605351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5704234061110586426721 : Int) * (-821481605351 : Int) * (6766810520008349904025440747520000 : Int) = (-4685923353818978775763797802984071 : Int) * 6154378315848907645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4685923353818978775763797802984071) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1321642679689130840629968896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (110428448547 : Int) * (1321642679689130840629968896 : Int) = (949282689177603594039140625 : Int) * 1230875663169781529 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.lo) = N3.frac (949282689177603594039140625) (1321642679689130840629968896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1321642679689130840629968896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4685923353818978775763797802984071 : Int) * 1321642679689130840629968896 + (949282689177603594039140625 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (174404014770351625716602197015929 : Int) * 6766810520008349904025440747520000 * 1321642679689130840629968896 := rfl
  have hBridge57 : ((q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.lo)) = N3.frac (174404014770351625716602197015929) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((139015011213 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-410740802675 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) - (1 : Rat)) = N3.frac (-410740802675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (135336210400166998080508814950400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5704234061110586426721 : Int) * (-410740802675 : Int) * (135336210400166998080508814950400 : Int) = (-93718467076265490834053744331147 : Int) * 6154378315848907645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) - (1 : Rat))) = N3.frac (-93718467076265490834053744331147) (135336210400166998080508814950400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (883427588379 : Int) * (10573141437513046725039751168 : Int) = (7594261513446617832074765625 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.hi) = N3.frac (7594261513446617832074765625) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (135336210400166998080508814950400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135336210400166998080508814950400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-93718467076265490834053744331147 : Int) * 10573141437513046725039751168 + (7594261513446617832074765625 : Int) * 135336210400166998080508814950400) * (135336210400166998080508814950400 : Int) = (3488080295851217416503255668853 : Int) * 135336210400166998080508814950400 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.hi)) = N3.frac (3488080295851217416503255668853) (135336210400166998080508814950400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (28338201816 : Int) * 6766810520008349904025440747520000 ≤ (174404014770351625716602197015929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4190337230132013407270283094523904 rfl
  have hInt80 : (174404014770351625716602197015929 : Int) * 1099511627776 < ((28338201816 : Int)+1) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2576473289876336496755157652996095 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.lo))) = N3.frac (28338201816) 1099511627776 := root129_rdn_cert (28338201816 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (135336210400166998080508814950400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((28338201821 : Int)-1) * 135336210400166998080508814950400 < (3488080295851217416503255668853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30848367821764600110593163132927 rfl
  have hInt84 : (3488080295851217416503255668853 : Int) * 1099511627776 ≤ (28338201821 : Int) * 135336210400166998080508814950400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104487842578402397969915651817472 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.hi))) = N3.frac (28338201821) 1099511627776 := root129_rup_cert (28338201821 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P06.g.lo = N3.frac (3542275227) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (28338201816 : Int) * 137438953472 = (3542275227 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.lo))) = q11EdgeS004G028082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P06.g.hi = N3.frac (28338201821) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28338201821 : Int) * 1099511627776 = (28338201821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P06AtanValue.hi))) = q11EdgeS004G028082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P06.l.lo = N3.frac (278030022425) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (278030022425 : Int) * 1099511627776 = (278030022425 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.lo) = q11EdgeS004G028082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P06.l.hi = N3.frac (139015011213) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (139015011213 : Int) * 549755813888 = (139015011213 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P06LogValue.hi) = q11EdgeS004G028082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P06.a.lo = N3.frac (110428448547) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (110428448547 : Int) * 137438953472 = (110428448547 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G028082P06AtanValue.lo = q11EdgeS004G028082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P06.a.hi = N3.frac (883427588379) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (883427588379 : Int) * 1099511627776 = (883427588379 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082P06AtanValue.hi = q11EdgeS004G028082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P06_exact : edge (q11EdgeS004G028082X - pinnedEdge 6) q11EdgeS004G028082Y = q11EdgeS004G028082P06 := by
  rw [q11EdgeS004G028082P06U_exact]
  exact q11EdgeS004G028082P06AtU_exact

end Li2Lean.P0.Q11Data
end
