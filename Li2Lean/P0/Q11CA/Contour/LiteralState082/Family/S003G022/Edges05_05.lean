/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082P05U : Rat := ((3775622005543595405677 : Rat) / 2551578223230983802500)
def q11EdgeS003G022082P05LogArgument : Rat := ((14931524929859046973003087209843142203828329 : Rat) / 6510551429266584209702819432017359006250000)
def q11EdgeS003G022082P05AtanArgument : Rat := ((3775622005543595405677 : Rat) / 822315876725000000000)
theorem q11EdgeS003G022082P05U_exact : q11EdgeS003G022082X - pinnedEdge 5 = q11EdgeS003G022082P05U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (28 : Int) * 5103156446461967605000) * (2551578223230983802500 : Int) = (3775622005543595405677 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 5) = N3.frac (3775622005543595405677) (2551578223230983802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P05U = N3.frac (3775622005543595405677) (2551578223230983802500) := rfl
  have hInt9 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3775622005543595405677 : Int) * 2551578223230983802500 = (3775622005543595405677 : Int) * 2551578223230983802500 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 5) = q11EdgeS003G022082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P05LogArgument_exact : q11EdgeS003G022082P05U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P05LogArgument := by
  have hBridge1 : q11EdgeS003G022082P05U = N3.frac (3775622005543595405677) (2551578223230983802500) := rfl
  have hInt2 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3775622005543595405677 : Int) * (3775622005543595405677 : Int) * (6510551429266584209702819432017359006250000 : Int) = (14255321528745041576277462209843142203828329 : Int) * 2551578223230983802500 * 2551578223230983802500 := rfl
  have hBridge6 : (q11EdgeS003G022082P05U * q11EdgeS003G022082P05U) = N3.frac (14255321528745041576277462209843142203828329) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05U ^ 2) = (q11EdgeS003G022082P05U * q11EdgeS003G022082P05U) := pow_two q11EdgeS003G022082P05U
  have hBridge8 : (q11EdgeS003G022082P05U ^ 2) = N3.frac (14255321528745041576277462209843142203828329) (6510551429266584209702819432017359006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14255321528745041576277462209843142203828329 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 6510551429266584209702819432017359006250000) * (6510551429266584209702819432017359006250000 : Int) = (14931524929859046973003087209843142203828329 : Int) * 6510551429266584209702819432017359006250000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P05U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (14931524929859046973003087209843142203828329) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P05LogArgument = N3.frac (14931524929859046973003087209843142203828329) (6510551429266584209702819432017359006250000) := rfl
  have hInt23 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14931524929859046973003087209843142203828329 : Int) * 6510551429266584209702819432017359006250000 = (14931524929859046973003087209843142203828329 : Int) * 6510551429266584209702819432017359006250000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P05U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P05AtanArgument_exact : q11EdgeS003G022082P05U / q11EdgeS003G022082Y = q11EdgeS003G022082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P05U = N3.frac (3775622005543595405677) (2551578223230983802500) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (822315876725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3775622005543595405677 : Int) * 1020631289292393521 * (822315876725000000000 : Int) = (3775622005543595405677 : Int) * 2551578223230983802500 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P05U / q11EdgeS003G022082Y) = N3.frac (3775622005543595405677) (822315876725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P05AtanArgument = N3.frac (3775622005543595405677) (822315876725000000000) := rfl
  have hInt10 : (822315876725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (822315876725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3775622005543595405677 : Int) * 822315876725000000000 = (3775622005543595405677 : Int) * 822315876725000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P05U / q11EdgeS003G022082Y) = q11EdgeS003G022082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P05LogK : Int := 1
def q11EdgeS003G022082P05LogDown : Rat := ((1260829090989 : Rat) / 1099511627776)
def q11EdgeS003G022082P05LogUp : Rat := ((630414545495 : Rat) / 549755813888)
def q11EdgeS003G022082P05LogY : Rat := ((161317463213 : Rat) / 2360340718765)
theorem q11EdgeS003G022082P05LogK_exact : logRed q11EdgeS003G022082P05LogArgument = q11EdgeS003G022082P05LogK := by
  have hBridge1 : q11EdgeS003G022082P05LogArgument = N3.frac (14931524929859046973003087209843142203828329) (6510551429266584209702819432017359006250000) := rfl
  have hInt2 : (6510551429266584209702819432017359006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1383743968960046326121564620375603905714231 : Int) * 14931524929859046973003087209843142203828329 + (3173526512084791172030590003619368229722921 : Int) * 6510551429266584209702819432017359006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P05LogArgument.num = (14931524929859046973003087209843142203828329 : Int) ∧ q11EdgeS003G022082P05LogArgument.den = (6510551429266584209702819432017359006250000 : Nat) := N3.canonical hInt2 (-1383743968960046326121564620375603905714231) (3173526512084791172030590003619368229722921) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14931524929859046973003087209843142203828329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14931524929859046973003087209843142203828329 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14931524929859046973003087209843142203828329 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6510551429266584209702819432017359006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6510551429266584209702819432017359006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6510551429266584209702819432017359006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13021102858533168419405638864034718012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14931524929859046973003087209843142203828329 : Int) * 1 * (13021102858533168419405638864034718012500000 : Int) = (14931524929859046973003087209843142203828329 : Int) * 6510551429266584209702819432017359006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P05LogArgument / pow2z (1 : Int)) = N3.frac (14931524929859046973003087209843142203828329) (13021102858533168419405638864034718012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13021102858533168419405638864034718012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13021102858533168419405638864034718012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14931524929859046973003087209843142203828329 : Int) * 3 ≤ (4 : Int) * 13021102858533168419405638864034718012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7289836644555532758613293826609445438515013 rfl
  have hBridge42 : (q11EdgeS003G022082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13021102858533168419405638864034718012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13021102858533168419405638864034718012499999 rfl
  have hInt45 : (2 : Int) * 13021102858533168419405638864034718012500000 ≤ (14931524929859046973003087209843142203828329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18752369072510804080197983901459990586484987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14931524929859046973003087209843142203828329 : Int) - (Nat.log2 6510551429266584209702819432017359006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G022082P05LogDown_exact : rdn (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK) = q11EdgeS003G022082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogArgument = N3.frac (14931524929859046973003087209843142203828329) (6510551429266584209702819432017359006250000) := rfl
  have hInt10 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13021102858533168419405638864034718012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14931524929859046973003087209843142203828329 : Int) * 1 * (13021102858533168419405638864034718012500000 : Int) = (14931524929859046973003087209843142203828329 : Int) * 6510551429266584209702819432017359006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK) = N3.frac (14931524929859046973003087209843142203828329) (13021102858533168419405638864034718012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13021102858533168419405638864034718012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1260829090989 : Int) * 13021102858533168419405638864034718012500000 ≤ (14931524929859046973003087209843142203828329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8600763381416388566215297524610258289566304 rfl
  have hInt18 : (14931524929859046973003087209843142203828329 : Int) * 1099511627776 < ((1260829090989 : Int)+1) * 13021102858533168419405638864034718012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4420339477116779853190341339424459722933695 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK)) = N3.frac (1260829090989) 1099511627776 := root129_rdn_cert (1260829090989 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P05LogDown = N3.frac (1260829090989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1260829090989 : Int) * 1099511627776 = (1260829090989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK)) = q11EdgeS003G022082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P05LogUp_exact : rup (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK) = q11EdgeS003G022082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogArgument = N3.frac (14931524929859046973003087209843142203828329) (6510551429266584209702819432017359006250000) := rfl
  have hInt10 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13021102858533168419405638864034718012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14931524929859046973003087209843142203828329 : Int) * 1 * (13021102858533168419405638864034718012500000 : Int) = (14931524929859046973003087209843142203828329 : Int) * 6510551429266584209702819432017359006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK) = N3.frac (14931524929859046973003087209843142203828329) (13021102858533168419405638864034718012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13021102858533168419405638864034718012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1260829090990 : Int)-1) * 13021102858533168419405638864034718012500000 < (14931524929859046973003087209843142203828329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8600763381416388566215297524610258289566303 rfl
  have hInt18 : (14931524929859046973003087209843142203828329 : Int) * 1099511627776 ≤ (1260829090990 : Int) * 13021102858533168419405638864034718012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4420339477116779853190341339424459722933696 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK)) = N3.frac (1260829090990) 1099511627776 := root129_rup_cert (1260829090990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P05LogUp = N3.frac (630414545495) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1260829090990 : Int) * 549755813888 = (630414545495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P05LogArgument / pow2z q11EdgeS003G022082P05LogK)) = q11EdgeS003G022082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P05LogY_exact : logCoordinate q11EdgeS003G022082P05LogDown = q11EdgeS003G022082P05LogY := by
  have hBridge1 : q11EdgeS003G022082P05LogDown = N3.frac (1260829090989) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1260829090989 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (161317463213 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P05LogDown - (1 : Rat)) = N3.frac (161317463213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1260829090989 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2360340718765 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P05LogDown + (1 : Rat)) = N3.frac (2360340718765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161317463213 : Int) * 1099511627776 * (2360340718765 : Int) = (161317463213 : Int) * 1099511627776 * (2360340718765 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P05LogDown - (1 : Rat)) / (q11EdgeS003G022082P05LogDown + (1 : Rat))) = N3.frac (161317463213) (2360340718765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P05LogDown = ((q11EdgeS003G022082P05LogDown - (1 : Rat)) / (q11EdgeS003G022082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P05LogDown = N3.frac (161317463213) (2360340718765) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt23 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161317463213 : Int) * 2360340718765 = (161317463213 : Int) * 2360340718765 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P05LogDown = q11EdgeS003G022082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P05LogH0 : Rat := ((3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812 : Rat) / 3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125)
def q11EdgeS003G022082P05LogH1 : Rat := ((223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823 : Rat) / 667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125)
def q11EdgeS003G022082P05LogH2 : Rat := ((24047131635438699797996998640222701904798831045630245352459735797853166778592 : Rat) / 119834377992648571921115183856571111716266155353041923786611492216759065578125)
def q11EdgeS003G022082P05LogH3 : Rat := ((3084004068880851816786139176409463941991352059134943 : Rat) / 21509584878808770161600052140307822871549869691333125)
def q11EdgeS003G022082P05LogH4 : Rat := ((61517501310698143528927796 : Rat) / 551549622557347605489397275)
def q11EdgeS003G022082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P05LogP1 : Rat := ((26023323937477608283369 : Rat) / 5571208308660076823125225)
def q11EdgeS003G022082P05LogP2 : Rat := ((677213388754895090115440063079848683001990161 : Rat) / 31038362018483073826262701501165689569336031300625)
def q11EdgeS003G022082P05LogP3 : Rat := ((17623343390365590748602632179120338063273191180054639827405837932409 : Rat) / 172921180364572253854423064728096842303414365588805084829165212433995765625)
def q11EdgeS003G022082P05LogP4 : Rat := ((458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921 : Rat) / 963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625)
def q11EdgeS003G022082P05LogP5 : Rat := ((11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849 : Rat) / 5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625)
def q11EdgeS003G022082P05LogP6 : Rat := ((310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281 : Rat) / 29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625)
theorem q11EdgeS003G022082P05LogH6_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 6 0 = q11EdgeS003G022082P05LogH6 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P05LogH5_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 5 1 = q11EdgeS003G022082P05LogH5 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26023323937477608283369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5571208308660076823125225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH6)) = q11EdgeS003G022082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 5 0 q11EdgeS003G022082P05LogH6 q11EdgeS003G022082P05LogH5 q11EdgeS003G022082P05LogH6_exact hBridge32
theorem q11EdgeS003G022082P05LogH4_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 4 2 = q11EdgeS003G022082P05LogH4 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH4 = N3.frac (61517501310698143528927796) (551549622557347605489397275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61283291395260845054377475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26023323937477608283369 : Int) * (1 : Int) * (61283291395260845054377475 : Int) = (26023323937477608283369 : Int) * 5571208308660076823125225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH5) = N3.frac (26023323937477608283369) (61283291395260845054377475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61283291395260845054377475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551549622557347605489397275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61283291395260845054377475 + (26023323937477608283369 : Int) * 9) * (551549622557347605489397275 : Int) = (61517501310698143528927796 : Int) * 9 * 61283291395260845054377475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH5)) = N3.frac (61517501310698143528927796) (551549622557347605489397275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551549622557347605489397275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551549622557347605489397275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61517501310698143528927796 : Int) * 551549622557347605489397275 = (61517501310698143528927796 : Int) * 551549622557347605489397275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH5)) = q11EdgeS003G022082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 4 1 q11EdgeS003G022082P05LogH5 q11EdgeS003G022082P05LogH4 q11EdgeS003G022082P05LogH5_exact hBridge32
theorem q11EdgeS003G022082P05LogH3_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 3 3 = q11EdgeS003G022082P05LogH3 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH3 = N3.frac (3084004068880851816786139176409463941991352059134943) (21509584878808770161600052140307822871549869691333125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P05LogH4 = N3.frac (61517501310698143528927796) (551549622557347605489397275) := rfl
  have hInt19 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551549622557347605489397275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3072797839829824308800007448615403267364267098761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26023323937477608283369 : Int) * (61517501310698143528927796 : Int) * (3072797839829824308800007448615403267364267098761875 : Int) = (1600889864432501140875961113437239232440708624724 : Int) * 5571208308660076823125225 * 551549622557347605489397275 := rfl
  have hBridge23 : ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH4) = N3.frac (1600889864432501140875961113437239232440708624724) (3072797839829824308800007448615403267364267098761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3072797839829824308800007448615403267364267098761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21509584878808770161600052140307822871549869691333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3072797839829824308800007448615403267364267098761875 + (1600889864432501140875961113437239232440708624724 : Int) * 7) * (21509584878808770161600052140307822871549869691333125 : Int) = (3084004068880851816786139176409463941991352059134943 : Int) * 7 * 3072797839829824308800007448615403267364267098761875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH4)) = N3.frac (3084004068880851816786139176409463941991352059134943) (21509584878808770161600052140307822871549869691333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21509584878808770161600052140307822871549869691333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21509584878808770161600052140307822871549869691333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3084004068880851816786139176409463941991352059134943 : Int) * 21509584878808770161600052140307822871549869691333125 = (3084004068880851816786139176409463941991352059134943 : Int) * 21509584878808770161600052140307822871549869691333125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH4)) = q11EdgeS003G022082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 3 2 q11EdgeS003G022082P05LogH4 q11EdgeS003G022082P05LogH3 q11EdgeS003G022082P05LogH4_exact hBridge32
theorem q11EdgeS003G022082P05LogH2_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 2 4 = q11EdgeS003G022082P05LogH2 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH2 = N3.frac (24047131635438699797996998640222701904798831045630245352459735797853166778592) (119834377992648571921115183856571111716266155353041923786611492216759065578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P05LogH3 = N3.frac (3084004068880851816786139176409463941991352059134943) (21509584878808770161600052140307822871549869691333125) := rfl
  have hInt19 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21509584878808770161600052140307822871549869691333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26023323937477608283369 : Int) * (3084004068880851816786139176409463941991352059134943 : Int) * (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) = (80256036908985413773961868908479561545599975021860595137437354501353662967 : Int) * 5571208308660076823125225 * 21509584878808770161600052140307822871549869691333125 := rfl
  have hBridge23 : ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH3) = N3.frac (80256036908985413773961868908479561545599975021860595137437354501353662967) (119834377992648571921115183856571111716266155353041923786611492216759065578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119834377992648571921115183856571111716266155353041923786611492216759065578125 + (80256036908985413773961868908479561545599975021860595137437354501353662967 : Int) * 5) * (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) = (24047131635438699797996998640222701904798831045630245352459735797853166778592 : Int) * 5 * 119834377992648571921115183856571111716266155353041923786611492216759065578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH3)) = N3.frac (24047131635438699797996998640222701904798831045630245352459735797853166778592) (119834377992648571921115183856571111716266155353041923786611492216759065578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24047131635438699797996998640222701904798831045630245352459735797853166778592 : Int) * 119834377992648571921115183856571111716266155353041923786611492216759065578125 = (24047131635438699797996998640222701904798831045630245352459735797853166778592 : Int) * 119834377992648571921115183856571111716266155353041923786611492216759065578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH3)) = q11EdgeS003G022082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 2 3 q11EdgeS003G022082P05LogH3 q11EdgeS003G022082P05LogH2 q11EdgeS003G022082P05LogH3_exact hBridge32
theorem q11EdgeS003G022082P05LogH1_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 1 5 = q11EdgeS003G022082P05LogH1 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH1 = N3.frac (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823) (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P05LogH2 = N3.frac (24047131635438699797996998640222701904798831045630245352459735797853166778592) (119834377992648571921115183856571111716266155353041923786611492216759065578125) := rfl
  have hInt19 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119834377992648571921115183856571111716266155353041923786611492216759065578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26023323937477608283369 : Int) * (24047131635438699797996998640222701904798831045630245352459735797853166778592 : Int) * (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) = (625786296316186983209722610304014563075137907011982279290829769208462693016690301337347784818836448 : Int) * 5571208308660076823125225 * 119834377992648571921115183856571111716266155353041923786611492216759065578125 := rfl
  have hBridge23 : ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH2) = N3.frac (625786296316186983209722610304014563075137907011982279290829769208462693016690301337347784818836448) (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 + (625786296316186983209722610304014563075137907011982279290829769208462693016690301337347784818836448 : Int) * 3) * (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) = (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823 : Int) * 3 * 667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH2)) = N3.frac (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823) (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823 : Int) * 667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 = (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823 : Int) * 667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH2)) = q11EdgeS003G022082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 1 4 q11EdgeS003G022082P05LogH2 q11EdgeS003G022082P05LogH1 q11EdgeS003G022082P05LogH2_exact hBridge32
theorem q11EdgeS003G022082P05LogH0_exact : hsum (q11EdgeS003G022082P05LogY ^ 2) 0 6 = q11EdgeS003G022082P05LogH0 := by
  have hBridge1 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt2 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge6 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge8 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P05LogH0 = N3.frac (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812) (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P05LogH1 = N3.frac (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823) (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125) := rfl
  have hInt19 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26023323937477608283369 : Int) * (223166547074901514429152149150298212090537184385603981474225013218956716562040956480871035212784070823 : Int) * (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) = (5807535346538508103815536854169195415309770102661462074744175283573174030759032018689335565874713249074330941860040749042687 : Int) * 5571208308660076823125225 * 667622282335755982337827279619982592582386139435775997584802550349244761607072798538601062283895703125 := rfl
  have hBridge23 : ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH1) = N3.frac (5807535346538508103815536854169195415309770102661462074744175283573174030759032018689335565874713249074330941860040749042687) (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 + (5807535346538508103815536854169195415309770102661462074744175283573174030759032018689335565874713249074330941860040749042687 : Int) * 1) * (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) = (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812 : Int) * 1 * 3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH1)) = N3.frac (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812) (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812 : Int) * 3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 = (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812 : Int) * 3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P05LogY ^ 2) * q11EdgeS003G022082P05LogH1)) = q11EdgeS003G022082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 0 5 q11EdgeS003G022082P05LogH1 q11EdgeS003G022082P05LogH0 q11EdgeS003G022082P05LogH1_exact hBridge32
theorem q11EdgeS003G022082P05LogP0_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P05LogP0 := by
  have hBridge1 : q11EdgeS003G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P05LogP1_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P05LogP1 := by
  have hBridge1 : q11EdgeS003G022082P05LogP1 = N3.frac (26023323937477608283369) (5571208308660076823125225) := rfl
  have hBridge2 : q11EdgeS003G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt4 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge8 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge10 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26023323937477608283369 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 1 * 5571208308660076823125225 := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogP0 * (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26023323937477608283369 : Int) * 5571208308660076823125225 = (26023323937477608283369 : Int) * 5571208308660076823125225 := rfl
  have hBridge19 : (q11EdgeS003G022082P05LogP0 * (q11EdgeS003G022082P05LogY ^ 2)) = q11EdgeS003G022082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 0 q11EdgeS003G022082P05LogP0 q11EdgeS003G022082P05LogP1 q11EdgeS003G022082P05LogP0_exact hBridge19
theorem q11EdgeS003G022082P05LogP2_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P05LogP2 := by
  have hBridge1 : q11EdgeS003G022082P05LogP2 = N3.frac (677213388754895090115440063079848683001990161) (31038362018483073826262701501165689569336031300625) := rfl
  have hBridge2 : q11EdgeS003G022082P05LogP1 = N3.frac (26023323937477608283369) (5571208308660076823125225) := rfl
  have hBridge3 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt4 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge8 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge10 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge9.trans hBridge8
  have hInt11 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31038362018483073826262701501165689569336031300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26023323937477608283369 : Int) * (26023323937477608283369 : Int) * (31038362018483073826262701501165689569336031300625 : Int) = (677213388754895090115440063079848683001990161 : Int) * 5571208308660076823125225 * 5571208308660076823125225 := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogP1 * (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (677213388754895090115440063079848683001990161) (31038362018483073826262701501165689569336031300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31038362018483073826262701501165689569336031300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31038362018483073826262701501165689569336031300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (677213388754895090115440063079848683001990161 : Int) * 31038362018483073826262701501165689569336031300625 = (677213388754895090115440063079848683001990161 : Int) * 31038362018483073826262701501165689569336031300625 := rfl
  have hBridge19 : (q11EdgeS003G022082P05LogP1 * (q11EdgeS003G022082P05LogY ^ 2)) = q11EdgeS003G022082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 1 q11EdgeS003G022082P05LogP1 q11EdgeS003G022082P05LogP2 q11EdgeS003G022082P05LogP1_exact hBridge19
theorem q11EdgeS003G022082P05LogP3_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P05LogP3 := by
  have hBridge1 : q11EdgeS003G022082P05LogP3 = N3.frac (17623343390365590748602632179120338063273191180054639827405837932409) (172921180364572253854423064728096842303414365588805084829165212433995765625) := rfl
  have hBridge2 : q11EdgeS003G022082P05LogP2 = N3.frac (677213388754895090115440063079848683001990161) (31038362018483073826262701501165689569336031300625) := rfl
  have hBridge3 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt4 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge8 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge10 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge9.trans hBridge8
  have hInt11 : (31038362018483073826262701501165689569336031300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172921180364572253854423064728096842303414365588805084829165212433995765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (677213388754895090115440063079848683001990161 : Int) * (26023323937477608283369 : Int) * (172921180364572253854423064728096842303414365588805084829165212433995765625 : Int) = (17623343390365590748602632179120338063273191180054639827405837932409 : Int) * 31038362018483073826262701501165689569336031300625 * 5571208308660076823125225 := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogP2 * (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (17623343390365590748602632179120338063273191180054639827405837932409) (172921180364572253854423064728096842303414365588805084829165212433995765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172921180364572253854423064728096842303414365588805084829165212433995765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172921180364572253854423064728096842303414365588805084829165212433995765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17623343390365590748602632179120338063273191180054639827405837932409 : Int) * 172921180364572253854423064728096842303414365588805084829165212433995765625 = (17623343390365590748602632179120338063273191180054639827405837932409 : Int) * 172921180364572253854423064728096842303414365588805084829165212433995765625 := rfl
  have hBridge19 : (q11EdgeS003G022082P05LogP2 * (q11EdgeS003G022082P05LogY ^ 2)) = q11EdgeS003G022082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 2 q11EdgeS003G022082P05LogP2 q11EdgeS003G022082P05LogP3 q11EdgeS003G022082P05LogP2_exact hBridge19
theorem q11EdgeS003G022082P05LogP4_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P05LogP4 := by
  have hBridge1 : q11EdgeS003G022082P05LogP4 = N3.frac (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921) (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625) := rfl
  have hBridge2 : q11EdgeS003G022082P05LogP3 = N3.frac (17623343390365590748602632179120338063273191180054639827405837932409) (172921180364572253854423064728096842303414365588805084829165212433995765625) := rfl
  have hBridge3 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt4 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge8 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge10 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge9.trans hBridge8
  have hInt11 : (172921180364572253854423064728096842303414365588805084829165212433995765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17623343390365590748602632179120338063273191180054639827405837932409 : Int) * (26023323937477608283369 : Int) * (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 : Int) = (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921 : Int) * 172921180364572253854423064728096842303414365588805084829165212433995765625 * 5571208308660076823125225 := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogP3 * (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921) (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921 : Int) * 963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 = (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921 : Int) * 963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 := rfl
  have hBridge19 : (q11EdgeS003G022082P05LogP3 * (q11EdgeS003G022082P05LogY ^ 2)) = q11EdgeS003G022082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 3 q11EdgeS003G022082P05LogP3 q11EdgeS003G022082P05LogP4 q11EdgeS003G022082P05LogP3_exact hBridge19
theorem q11EdgeS003G022082P05LogP5_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P05LogP5 := by
  have hBridge1 : q11EdgeS003G022082P05LogP5 = N3.frac (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849) (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625) := rfl
  have hBridge2 : q11EdgeS003G022082P05LogP4 = N3.frac (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921) (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625) := rfl
  have hBridge3 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt4 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge8 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge10 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge9.trans hBridge8
  have hInt11 : (963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458617973908888667693151549538874455916094040993168044533228338799592598469619886740805921 : Int) * (26023323937477608283369 : Int) * (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 : Int) = (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849 : Int) * 963379916790412672926157690649325530421913621119445883960754040908001099000105048396249729125390625 * 5571208308660076823125225 := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogP4 * (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849) (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849 : Int) * 5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 = (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849 : Int) * 5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 := rfl
  have hBridge19 : (q11EdgeS003G022082P05LogP4 * (q11EdgeS003G022082P05LogY ^ 2)) = q11EdgeS003G022082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 4 q11EdgeS003G022082P05LogP4 q11EdgeS003G022082P05LogP5 q11EdgeS003G022082P05LogP4_exact hBridge19
theorem q11EdgeS003G022082P05LogP6_exact : (q11EdgeS003G022082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P05LogP6 := by
  have hBridge1 : q11EdgeS003G022082P05LogP6 = N3.frac (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281) (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625) := rfl
  have hBridge2 : q11EdgeS003G022082P05LogP5 = N3.frac (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849) (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625) := rfl
  have hBridge3 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hInt4 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge8 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge10 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge9.trans hBridge8
  have hInt11 : (5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11934764098580663666288022437471096541491965512943058767983360326576645645376265724984876889234851497172401027849 : Int) * (26023323937477608283369 : Int) * (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 : Int) = (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281 : Int) * 5367190196819000533092355600747732018691073611264269551234590534461151381248466563979130821580071744746431284713711416015625 * 5571208308660076823125225 := rfl
  have hBridge15 : (q11EdgeS003G022082P05LogP5 * (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281) (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281 : Int) * 29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 = (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281 : Int) * 29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 := rfl
  have hBridge19 : (q11EdgeS003G022082P05LogP5 * (q11EdgeS003G022082P05LogY ^ 2)) = q11EdgeS003G022082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05LogY ^ 2) 5 q11EdgeS003G022082P05LogP5 q11EdgeS003G022082P05LogP6 q11EdgeS003G022082P05LogP5_exact hBridge19
def q11EdgeS003G022082P05LogPositive : QI := ⟨((912650272469 : Rat) / 1099511627776), ((912650272471 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P05LogPositive_exact : logPos q11EdgeS003G022082P05LogArgument q11EdgeS003G022082P05LogK = q11EdgeS003G022082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P05LogArgument q11EdgeS003G022082P05LogK q11EdgeS003G022082P05LogDown q11EdgeS003G022082P05LogUp q11EdgeS003G022082P05LogY q11EdgeS003G022082P05LogH0 q11EdgeS003G022082P05LogP6 q11EdgeS003G022082P05LogPositive
    q11EdgeS003G022082P05LogDown_exact q11EdgeS003G022082P05LogUp_exact q11EdgeS003G022082P05LogY_exact q11EdgeS003G022082P05LogH0_exact q11EdgeS003G022082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P05LogDown = N3.frac (1260829090989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P05LogUp = N3.frac (630414545495) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G022082P05LogY = N3.frac (161317463213) (2360340718765) := rfl
  have hBridge7 : q11EdgeS003G022082P05LogH0 = N3.frac (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812) (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125) := rfl
  have hBridge8 : q11EdgeS003G022082P05LogP6 = N3.frac (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281) (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1260829090989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260829090988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2360340718765 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2360340718764 rfl
  have hInt15 : (0 : Int) * 2360340718765 ≤ (161317463213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161317463213 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G022082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161317463213 : Int) * (3725270341742105877536817968172347484368223782708800261080315415665151081235946360856226994920864432358351211248462052047870812 : Int) * (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) = (600951161312462103232696715633720070153424032613278591608188577704999813473366951640665621435124085913128448353907768884058891029786438956 : Int) * 2360340718765 * 3719462806395567369433002431318178288952914012606138799005571240381577907205187328837537659354989719109276880306602011298828125 := rfl
  have hBridge21 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0) = N3.frac (600951161312462103232696715633720070153424032613278591608188577704999813473366951640665621435124085913128448353907768884058891029786438956) (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (600951161312462103232696715633720070153424032613278591608188577704999813473366951640665621435124085913128448353907768884058891029786438956 : Int) * (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) = (1201902322624924206465393431267440140306848065226557183216377155409999626946733903281331242870248171826256896707815537768117782059572877912 : Int) * 1 * 8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) = N3.frac (1201902322624924206465393431267440140306848065226557183216377155409999626946733903281331242870248171826256896707815537768117782059572877912) (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (70578281782168185308725363836216362167973401380740412423760253595847269310560741774618956747063790626085691460420589591184138187742042255018631276352628173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161317463213 : Int) * (310582232254742554705796355696467244646532105386885635085601593853518776672019440167765973119629027885560089663238435333868012052543281 : Int) * (70578281782168185308725363836216362167973401380740412423760253595847269310560741774618956747063790626085691460420589591184138187742042255018631276352628173828125 : Int) = (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * 2360340718765 * 29901734618676928796445697424491663426973630193971676137212628194333259280703472753835194436695671528051613581264798229658201211463199580429931640625 := rfl
  have hBridge31 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) = N3.frac (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853) (70578281782168185308725363836216362167973401380740412423760253595847269310560741774618956747063790626085691460420589591184138187742042255018631276352628173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2360340718765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (161317463213 : Int) * (161317463213 : Int) * (5571208308660076823125225 : Int) = (26023323937477608283369 : Int) * 2360340718765 * 2360340718765 := rfl
  have hBridge36 : (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) = N3.frac (26023323937477608283369) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G022082P05LogY ^ 2) = (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogY) := pow_two q11EdgeS003G022082P05LogY
  have hBridge38 : (q11EdgeS003G022082P05LogY ^ 2) = N3.frac (26023323937477608283369) (5571208308660076823125225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5571208308660076823125225 - (26023323937477608283369 : Int) * 1) * (5571208308660076823125225 : Int) = (5545184984722599214841856 : Int) * 1 * 5571208308660076823125225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2)) = N3.frac (5545184984722599214841856) (5571208308660076823125225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (70578281782168185308725363836216362167973401380740412423760253595847269310560741774618956747063790626085691460420589591184138187742042255018631276352628173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5571208308660076823125225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70248607968515779496559443661733747622740424705523749864203221345209611215256301917938668013043075016475793589757149183704972721828418888582130198118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5545184984722599214841856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * 5571208308660076823125225 * (70248607968515779496559443661733747622740424705523749864203221345209611215256301917938668013043075016475793589757149183704972721828418888582130198118400000000000 : Int) = (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * 70578281782168185308725363836216362167973401380740412423760253595847269310560741774618956747063790626085691460420589591184138187742042255018631276352628173828125 * (5545184984722599214841856 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))) = N3.frac (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853) (70248607968515779496559443661733747622740424705523749864203221345209611215256301917938668013043075016475793589757149183704972721828418888582130198118400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70248607968515779496559443661733747622740424705523749864203221345209611215256301917938668013043075016475793589757149183704972721828418888582130198118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * (35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 : Int) = (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * 1 * 70248607968515779496559443661733747622740424705523749864203221345209611215256301917938668013043075016475793589757149183704972721828418888582130198118400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2)))) = N3.frac (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853) (35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G022082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G022082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G022082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((630414545495 : Int) * 1099511627776 - (1260829090989 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G022082P05LogUp - q11EdgeS003G022082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1260829090989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1260829090989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1260829090989 : Int) = (1 : Int) * 1099511627776 * (1260829090989 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G022082P05LogUp - q11EdgeS003G022082P05LogDown) / q11EdgeS003G022082P05LogDown) = N3.frac (1) (1260829090989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (901523802262619170205846193658916427825168783720888123257274673930190010595789207946879572834052796044772684401883414524213816596798042403470670875852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1201902322624924206465393431267440140306848065226557183216377155409999626946733903281331242870248171826256896707815537768117782059572877912 : Int) * 35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 - (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * 8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625) * (901523802262619170205846193658916427825168783720888123257274673930190010595789207946879572834052796044772684401883414524213816596798042403470670875852800000000000 : Int) = (123421679861534766789540025143700722128726602376856308583095247479318854584048672080179768495534098851489024101778584191324506366342433636110340826645440671007341 : Int) * 8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 * 35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) = N3.frac (123421679861534766789540025143700722128726602376856308583095247479318854584048672080179768495534098851489024101778584191324506366342433636110340826645440671007341) (901523802262619170205846193658916427825168783720888123257274673930190010595789207946879572834052796044772684401883414524213816596798042403470670875852800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G022082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (901523802262619170205846193658916427825168783720888123257274673930190010595789207946879572834052796044772684401883414524213816596798042403470670875852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8803943381470890334041466734950355740480163903524298078684322987599511822224503983856245828457546836374733246112142719963025552703105882846393270272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((123421679861534766789540025143700722128726602376856308583095247479318854584048672080179768495534098851489024101778584191324506366342433636110340826645440671007341 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 901523802262619170205846193658916427825168783720888123257274673930190010595789207946879572834052796044772684401883414524213816596798042403470670875852800000000000) * (8803943381470890334041466734950355740480163903524298078684322987599511822224503983856245828457546836374733246112142719963025552703105882846393270272000000000000000000000 : Int) = (7307718375073739144886669431111922465059272855239534192336033739675631625807501077965377253576047266711316840931428654398404816218472374321845979902560646917727612204549 : Int) * 901523802262619170205846193658916427825168783720888123257274673930190010595789207946879572834052796044772684401883414524213816596798042403470670875852800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogK : Rat) * L2.lo)) = N3.frac (7307718375073739144886669431111922465059272855239534192336033739675631625807501077965377253576047266711316840931428654398404816218472374321845979902560646917727612204549) (8803943381470890334041466734950355740480163903524298078684322987599511822224503983856245828457546836374733246112142719963025552703105882846393270272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (540914281357571502123507716195349856695101270232532873954364804358114006357473524768127743700431677626863610641130048714528289958078825442082402525511680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1201902322624924206465393431267440140306848065226557183216377155409999626946733903281331242870248171826256896707815537768117782059572877912 : Int) * 35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 + (50102337826365854113537943647934317732326414098772362570559677222439182166393258605684441917118902554135790938150447850418932407283591355807821853 : Int) * 8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625) * (540914281357571502123507716195349856695101270232532873954364804358114006357473524768127743700431677626863610641130048714528289958078825442082402525511680000000000 : Int) = (74053007916922403225729067154527130245900317803099940803411390676358485988487654374918586009685514391704461723265817897155598853599253084784348830601023283517477 : Int) * 8779199513867397523677473249249541488957538919756013923696163888761666190357536332084864050794712159891576047242281864923870627764697265625 * 35124303984257889748279721830866873811370212352761874932101610672604805607628150958969334006521537508237896794878574591852486360914209444291065099059200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) = N3.frac (74053007916922403225729067154527130245900317803099940803411390676358485988487654374918586009685514391704461723265817897155598853599253084784348830601023283517477) (540914281357571502123507716195349856695101270232532873954364804358114006357473524768127743700431677626863610641130048714528289958078825442082402525511680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (540914281357571502123507716195349856695101270232532873954364804358114006357473524768127743700431677626863610641130048714528289958078825442082402525511680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1260829090989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (60101586817507944680389746243927761855011252248059208217151644928679334039719280529791971522270186402984845626792227634947587773119869493564711391723520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((74053007916922403225729067154527130245900317803099940803411390676358485988487654374918586009685514391704461723265817897155598853599253084784348830601023283517477 : Int) * 1260829090989 + (1 : Int) * 540914281357571502123507716195349856695101270232532873954364804358114006357473524768127743700431677626863610641130048714528289958078825442082402525511680000000000) * (60101586817507944680389746243927761855011252248059208217151644928679334039719280529791971522270186402984845626792227634947587773119869493564711391723520000000000 : Int) = (8228111990816824219886254919077214422946480047914538362586489371516416911391365102328583430448611176205488137712674914791972481062411083258764671404238142613053 : Int) * 540914281357571502123507716195349856695101270232532873954364804358114006357473524768127743700431677626863610641130048714528289958078825442082402525511680000000000 * 1260829090989 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogUp - q11EdgeS003G022082P05LogDown) / q11EdgeS003G022082P05LogDown)) = N3.frac (8228111990816824219886254919077214422946480047914538362586489371516416911391365102328583430448611176205488137712674914791972481062411083258764671404238142613053) (60101586817507944680389746243927761855011252248059208217151644928679334039719280529791971522270186402984845626792227634947587773119869493564711391723520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G022082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (60101586817507944680389746243927761855011252248059208217151644928679334039719280529791971522270186402984845626792227634947587773119869493564711391723520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2934647793823630111347155578316785246826721301174766026228107662533170607408167994618748609485848945458244415370714239987675184234368627615464423424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8228111990816824219886254919077214422946480047914538362586489371516416911391365102328583430448611176205488137712674914791972481062411083258764671404238142613053 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 60101586817507944680389746243927761855011252248059208217151644928679334039719280529791971522270186402984845626792227634947587773119869493564711391723520000000000) * (2934647793823630111347155578316785246826721301174766026228107662533170607408167994618748609485848945458244415370714239987675184234368627615464423424000000000000000000000 : Int) = (2435906125026915641100424063120380774113756461302242788342243218814885956031143195027128267376230788121025462396236609820952170295466104029467354827594855973200625522857 : Int) * 60101586817507944680389746243927761855011252248059208217151644928679334039719280529791971522270186402984845626792227634947587773119869493564711391723520000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogUp - q11EdgeS003G022082P05LogDown) / q11EdgeS003G022082P05LogDown)) + ((q11EdgeS003G022082P05LogK : Rat) * L2.hi)) = N3.frac (2435906125026915641100424063120380774113756461302242788342243218814885956031143195027128267376230788121025462396236609820952170295466104029467354827594855973200625522857) (2934647793823630111347155578316785246826721301174766026228107662533170607408167994618748609485848945458244415370714239987675184234368627615464423424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8803943381470890334041466734950355740480163903524298078684322987599511822224503983856245828457546836374733246112142719963025552703105882846393270272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (912650272469 : Int) * 8803943381470890334041466734950355740480163903524298078684322987599511822224503983856245828457546836374733246112142719963025552703105882846393270272000000000000000000000 ≤ (7307718375073739144886669431111922465059272855239534192336033739675631625807501077965377253576047266711316840931428654398404816218472374321845979902560646917727612204549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4855361870189171648247795460323741946122179330181345418915790327970590109807897580099293008946340801557295491129385218071781688382846092157481021502284046005354861953024 rfl
  have hInt114 : (7307718375073739144886669431111922465059272855239534192336033739675631625807501077965377253576047266711316840931428654398404816218472374321845979902560646917727612204549 : Int) * 1099511627776 < ((912650272469 : Int)+1) * 8803943381470890334041466734950355740480163903524298078684322987599511822224503983856245828457546836374733246112142719963025552703105882846393270272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3948581511281718685793671274626613794357984573342952659768532659628921712416606403756952819511206034817437754982757501891243864320259790688912248769715953994645138046975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogK : Rat) * L2.lo))) = N3.frac (912650272469) 1099511627776 := root129_rdn_cert (912650272469 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2934647793823630111347155578316785246826721301174766026228107662533170607408167994618748609485848945458244415370714239987675184234368627615464423424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((912650272471 : Int)-1) * 2934647793823630111347155578316785246826721301174766026228107662533170607408167994618748609485848945458244415370714239987675184234368627615464423424000000000000000000000 < (2435906125026915641100424063120380774113756461302242788342243218814885956031143195027128267376230788121025462396236609820952170295466104029467354827594855973200625522857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252184113483892215075155295867932166563376004155253519060041871544298122088817523888403776667135953690985177418182338453914582399031553236741596858096401257911164076031 rfl
  have hInt118 : (2435906125026915641100424063120380774113756461302242788342243218814885956031143195027128267376230788121025462396236609820952170295466104029467354827594855973200625522857 : Int) * 1099511627776 ≤ (912650272471 : Int) * 2934647793823630111347155578316785246826721301174766026228107662533170607408167994618748609485848945458244415370714239987675184234368627615464423424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1682463680339737896272000282448853080263345297019512507168065790988872485319350470730344832818712991767259237952531901533760601835337074378722826565903598742088835923968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogUp - q11EdgeS003G022082P05LogDown) / q11EdgeS003G022082P05LogDown)) + ((q11EdgeS003G022082P05LogK : Rat) * L2.hi))) = N3.frac (912650272471) 1099511627776 := root129_rup_cert (912650272471 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G022082P05LogPositive.lo = N3.frac (912650272469) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G022082P05LogPositive.hi = N3.frac (912650272471) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (912650272469 : Int) * 1099511627776 = (912650272469 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogK : Rat) * L2.lo))) = q11EdgeS003G022082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (912650272471 : Int) * 1099511627776 = (912650272471 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P05LogY * q11EdgeS003G022082P05LogP6) / ((1 : Rat) - (q11EdgeS003G022082P05LogY ^ 2))))) + ((q11EdgeS003G022082P05LogUp - q11EdgeS003G022082P05LogDown) / q11EdgeS003G022082P05LogDown)) + ((q11EdgeS003G022082P05LogK : Rat) * L2.hi))) = q11EdgeS003G022082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G022082P05LogValue : QI := ⟨((912650272469 : Rat) / 1099511627776), ((912650272471 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P05LogValue_exact : logI q11EdgeS003G022082P05LogArgument = q11EdgeS003G022082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P05LogArgument q11EdgeS003G022082P05LogK q11EdgeS003G022082P05LogPositive q11EdgeS003G022082P05LogValue q11EdgeS003G022082P05LogK_exact q11EdgeS003G022082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P05LogArgument = N3.frac (14931524929859046973003087209843142203828329) (6510551429266584209702819432017359006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6510551429266584209702819432017359006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6510551429266584209702819432017359006249999 rfl
  have hInt7 : (0 : Int) * 6510551429266584209702819432017359006250000 < (14931524929859046973003087209843142203828329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14931524929859046973003087209843142203828328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P05LogPositive.lo = N3.frac (912650272469) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082P05LogPositive.hi = N3.frac (912650272471) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082P05LogValue.lo = N3.frac (912650272469) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082P05LogValue.hi = N3.frac (912650272471) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (912650272469 : Int) * 1099511627776 = (912650272469 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082P05LogPositive.lo = q11EdgeS003G022082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (912650272471 : Int) * 1099511627776 = (912650272471 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082P05LogPositive.hi = q11EdgeS003G022082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P05AtanMagnitude : Rat := ((3775622005543595405677 : Rat) / 822315876725000000000)
def q11EdgeS003G022082P05AtanReduced : Rat := ((822315876725000000000 : Rat) / 3775622005543595405677)
def q11EdgeS003G022082P05AtanRatio : Rat := ((-486358498643595405677 : Rat) / 15924803898899381622708)
def q11EdgeS003G022082P05AtanDown : Rat := ((-16790059957 : Rat) / 549755813888)
def q11EdgeS003G022082P05AtanUp : Rat := ((-33580119913 : Rat) / 1099511627776)
def q11EdgeS003G022082P05AtanIndex : Nat := 1
theorem q11EdgeS003G022082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P05AtanArgument = q11EdgeS003G022082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P05AtanArgument = N3.frac (3775622005543595405677) (822315876725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (822315876725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822315876724999999999 rfl
  have hInt5 : (0 : Int) * 822315876725000000000 ≤ (3775622005543595405677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3775622005543595405677 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P05AtanMagnitude = N3.frac (3775622005543595405677) (822315876725000000000) := rfl
  have hInt8 : (822315876725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (822315876725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3775622005543595405677 : Int) * 822315876725000000000 = (3775622005543595405677 : Int) * 822315876725000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P05AtanArgument = q11EdgeS003G022082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P05AtanMagnitude = q11EdgeS003G022082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P05AtanMagnitude = N3.frac (3775622005543595405677) (822315876725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (822315876725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822315876724999999999 rfl
  have hInt5 : (1 : Int) * 822315876725000000000 < (3775622005543595405677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2953306128818595405676 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (822315876725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 822315876725000000000 * (3775622005543595405677 : Int) = (822315876725000000000 : Int) * 1 * (3775622005543595405677 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P05AtanMagnitude) = N3.frac (822315876725000000000) (3775622005543595405677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P05AtanReduced = N3.frac (822315876725000000000) (3775622005543595405677) := rfl
  have hInt14 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (822315876725000000000 : Int) * 3775622005543595405677 = (822315876725000000000 : Int) * 3775622005543595405677 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P05AtanMagnitude) = q11EdgeS003G022082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P05AtanIndex_exact : atIdx q11EdgeS003G022082P05AtanReduced = q11EdgeS003G022082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P05AtanReduced = N3.frac (822315876725000000000) (3775622005543595405677) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3775622005543595405677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3775622005543595405676 rfl
  have hInt12 : (1 : Int) * 3775622005543595405677 ≤ (822315876725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2802905008256404594323 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3775622005543595405677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3775622005543595405676 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (822315876725000000000 : Int) * 8 < (3 : Int) * 3775622005543595405677 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4748339002830786217030 rfl
  have hBridge25 : q11EdgeS003G022082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P05AtanIndex]
theorem q11EdgeS003G022082P05AtanRatio_exact : (q11EdgeS003G022082P05AtanReduced - (q11EdgeS003G022082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P05AtanReduced * ((q11EdgeS003G022082P05AtanIndex : Rat) / 4)) = q11EdgeS003G022082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P05AtanReduced = N3.frac (822315876725000000000) (3775622005543595405677) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15102488022174381622708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((822315876725000000000 : Int) * 4 - (1 : Int) * 3775622005543595405677) * (15102488022174381622708 : Int) = (-486358498643595405677 : Int) * 3775622005543595405677 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P05AtanReduced - ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-486358498643595405677) (15102488022174381622708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (822315876725000000000 : Int) * (1 : Int) * (3775622005543595405677 : Int) = (205578969181250000000 : Int) * 3775622005543595405677 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P05AtanReduced * ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (205578969181250000000) (3775622005543595405677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3775622005543595405677 + (205578969181250000000 : Int) * 1) * (3775622005543595405677 : Int) = (3981200974724845405677 : Int) * 1 * 3775622005543595405677 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P05AtanReduced * ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3981200974724845405677) (3775622005543595405677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15102488022174381622708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3775622005543595405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15924803898899381622708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3981200974724845405677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-486358498643595405677 : Int) * 3775622005543595405677 * (15924803898899381622708 : Int) = (-486358498643595405677 : Int) * 15102488022174381622708 * (3981200974724845405677 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P05AtanReduced - ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P05AtanReduced * ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-486358498643595405677) (15924803898899381622708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P05AtanRatio = N3.frac (-486358498643595405677) (15924803898899381622708) := rfl
  have hInt35 : (15924803898899381622708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15924803898899381622708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-486358498643595405677 : Int) * 15924803898899381622708 = (-486358498643595405677 : Int) * 15924803898899381622708 := rfl
  have hBridge38 : ((q11EdgeS003G022082P05AtanReduced - ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P05AtanReduced * ((q11EdgeS003G022082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P05AtanDown_exact : rdn q11EdgeS003G022082P05AtanRatio = q11EdgeS003G022082P05AtanDown := by
  have hBridge1 : q11EdgeS003G022082P05AtanRatio = N3.frac (-486358498643595405677) (15924803898899381622708) := rfl
  have hInt2 : 0 < (15924803898899381622708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-33580119914 : Int) * 15924803898899381622708 ≤ (-486358498643595405677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5664894937909204122760 rfl
  have hInt4 : (-486358498643595405677 : Int) * 1099511627776 < ((-33580119914 : Int)+1) * 15924803898899381622708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10259908960990177499947 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P05AtanRatio) = N3.frac (-33580119914) 1099511627776 := root129_rdn_cert (-33580119914 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33580119914 : Int) * 549755813888 = (-16790059957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P05AtanRatio) = q11EdgeS003G022082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P05AtanUp_exact : rup q11EdgeS003G022082P05AtanRatio = q11EdgeS003G022082P05AtanUp := by
  have hBridge1 : q11EdgeS003G022082P05AtanRatio = N3.frac (-486358498643595405677) (15924803898899381622708) := rfl
  have hInt2 : 0 < (15924803898899381622708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-33580119913 : Int)-1) * 15924803898899381622708 < (-486358498643595405677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5664894937909204122759 rfl
  have hInt4 : (-486358498643595405677 : Int) * 1099511627776 ≤ (-33580119913 : Int) * 15924803898899381622708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10259908960990177499948 rfl
  have hBridge5 : (rup q11EdgeS003G022082P05AtanRatio) = N3.frac (-33580119913) 1099511627776 := root129_rup_cert (-33580119913 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P05AtanUp = N3.frac (-33580119913) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33580119913 : Int) * 1099511627776 = (-33580119913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P05AtanRatio) = q11EdgeS003G022082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P05AtanH0 : Rat := ((794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407 : Rat) / (315 * 2 ^ 390))
def q11EdgeS003G022082P05AtanH1 : Rat := ((875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297 : Rat) / (315 * 2 ^ 312))
def q11EdgeS003G022082P05AtanH2 : Rat := ((1738082151834954932981096309876875332655004617002551196568791141964644167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G022082P05AtanH3 : Rat := ((821498719887540353947997595647185254554051239565 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G022082P05AtanH4 : Rat := ((302000804447272121533213 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G022082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P05AtanP1 : Rat := ((281906113359654841849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082P05AtanP2 : Rat := ((79471056749546566103914251139429201738801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082P05AtanP3 : Rat := ((22403376732849237309683094858586611394286908790013789461883049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082P05AtanP4 : Rat := ((6315648860889650820723797301168780009678765604459400166603309403621267801828917601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082P05AtanP5 : Rat := ((1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082P05AtanP6 : Rat := ((501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082P05AtanH6_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 6 0 = q11EdgeS003G022082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P05AtanH5_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 5 1 = q11EdgeS003G022082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-281906113359654841849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH6)) = q11EdgeS003G022082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P05AtanDown ^ 2) 5 0 q11EdgeS003G022082P05AtanH6 q11EdgeS003G022082P05AtanH5 q11EdgeS003G022082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e811e48a3e24d83b : q11EdgeS003G022082P05AtanH4 = N3.frac (302000804447272121533213) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanH4_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 4 2 = q11EdgeS003G022082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH4 = N3.frac (302000804447272121533213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e811e48a3e24d83b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-281906113359654841849 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-25627828487241349259 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH5) = N3.frac (-25627828487241349259) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-25627828487241349259 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302000804447272121533213 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH5)) = N3.frac (302000804447272121533213) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302000804447272121533213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302000804447272121533213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH5)) = q11EdgeS003G022082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P05AtanDown ^ 2) 4 1 q11EdgeS003G022082P05AtanH5 q11EdgeS003G022082P05AtanH4 q11EdgeS003G022082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cce6a1df8aa75384 : q11EdgeS003G022082P05AtanH3 = N3.frac (821498719887540353947997595647185254554051239565) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanH3_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 3 3 = q11EdgeS003G022082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH3 = N3.frac (821498719887540353947997595647185254554051239565) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cce6a1df8aa75384
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P05AtanH4 = N3.frac (302000804447272121533213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e811e48a3e24d83b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-281906113359654841849 : Int) * (302000804447272121533213 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-85135873013219648796446107960563428915830837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH4) = N3.frac (-85135873013219648796446107960563428915830837) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-85135873013219648796446107960563428915830837 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821498719887540353947997595647185254554051239565 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH4)) = N3.frac (821498719887540353947997595647185254554051239565) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821498719887540353947997595647185254554051239565 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821498719887540353947997595647185254554051239565 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH4)) = q11EdgeS003G022082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P05AtanDown ^ 2) 3 2 q11EdgeS003G022082P05AtanH4 q11EdgeS003G022082P05AtanH3 q11EdgeS003G022082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5c56b9877eccf18 : q11EdgeS003G022082P05AtanH2 = N3.frac (1738082151834954932981096309876875332655004617002551196568791141964644167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanH2_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 2 4 = q11EdgeS003G022082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH2 = N3.frac (1738082151834954932981096309876875332655004617002551196568791141964644167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c5c56b9877eccf18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P05AtanH3 = N3.frac (821498719887540353947997595647185254554051239565) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cce6a1df8aa75384
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-281906113359654841849 : Int) * (821498719887540353947997595647185254554051239565 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-231585511253428290492433483387016272534968796877243066432992486555685 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH3) = N3.frac (-231585511253428290492433483387016272534968796877243066432992486555685) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-231585511253428290492433483387016272534968796877243066432992486555685 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738082151834954932981096309876875332655004617002551196568791141964644167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH3)) = N3.frac (1738082151834954932981096309876875332655004617002551196568791141964644167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738082151834954932981096309876875332655004617002551196568791141964644167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738082151834954932981096309876875332655004617002551196568791141964644167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH3)) = q11EdgeS003G022082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P05AtanDown ^ 2) 2 3 q11EdgeS003G022082P05AtanH3 q11EdgeS003G022082P05AtanH2 q11EdgeS003G022082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ebd4e958b0b6b67 : q11EdgeS003G022082P05AtanH1 = N3.frac (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanH1_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 1 5 = q11EdgeS003G022082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH1 = N3.frac (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9ebd4e958b0b6b67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P05AtanH2 = N3.frac (1738082151834954932981096309876875332655004617002551196568791141964644167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c5c56b9877eccf18
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-281906113359654841849 : Int) * (1738082151834954932981096309876875332655004617002551196568791141964644167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-489975984123577624125646684767392021049759416004567869714624214971558310159499076031945344783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH2) = N3.frac (-489975984123577624125646684767392021049759416004567869714624214971558310159499076031945344783) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-489975984123577624125646684767392021049759416004567869714624214971558310159499076031945344783 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH2)) = N3.frac (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH2)) = q11EdgeS003G022082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P05AtanDown ^ 2) 1 4 q11EdgeS003G022082P05AtanH2 q11EdgeS003G022082P05AtanH1 q11EdgeS003G022082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed08b1469e2c81a3 : q11EdgeS003G022082P05AtanH0 = N3.frac (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanH0_exact : hsum (-q11EdgeS003G022082P05AtanDown ^ 2) 0 6 = q11EdgeS003G022082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge8 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (-281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P05AtanH0 = N3.frac (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed08b1469e2c81a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P05AtanH1 = N3.frac (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9ebd4e958b0b6b67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-281906113359654841849 : Int) * (875598456717812198358207474986337967483965767331841294803876660243360751092056351519323598125297 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-246836557797030399177220468742747391385066184424691573044111278205283109109050328020041541082554843791768325421154153 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH1) = N3.frac (-246836557797030399177220468742747391385066184424691573044111278205283109109050328020041541082554843791768325421154153) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-246836557797030399177220468742747391385066184424691573044111278205283109109050328020041541082554843791768325421154153 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH1)) = N3.frac (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P05AtanDown ^ 2)) * q11EdgeS003G022082P05AtanH1)) = q11EdgeS003G022082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P05AtanDown ^ 2) 0 5 q11EdgeS003G022082P05AtanH1 q11EdgeS003G022082P05AtanH0 q11EdgeS003G022082P05AtanH1_exact hBridge33
theorem q11EdgeS003G022082P05AtanP0_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b43a64cbbb506570 : q11EdgeS003G022082P05AtanP1 = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanP1_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP1 = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b43a64cbbb506570
  have hBridge2 : q11EdgeS003G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge10 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (281906113359654841849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05AtanP0 * (q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281906113359654841849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (281906113359654841849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P05AtanP0 * (q11EdgeS003G022082P05AtanDown ^ 2)) = q11EdgeS003G022082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05AtanDown ^ 2) 0 q11EdgeS003G022082P05AtanP0 q11EdgeS003G022082P05AtanP1 q11EdgeS003G022082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd22e9d96752d25c : q11EdgeS003G022082P05AtanP2 = N3.frac (79471056749546566103914251139429201738801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanP2_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP2 = N3.frac (79471056749546566103914251139429201738801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd22e9d96752d25c
  have hBridge2 : q11EdgeS003G022082P05AtanP1 = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b43a64cbbb506570
  have hBridge3 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge10 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281906113359654841849 : Int) * (281906113359654841849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (79471056749546566103914251139429201738801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05AtanP1 * (q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (79471056749546566103914251139429201738801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79471056749546566103914251139429201738801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (79471056749546566103914251139429201738801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P05AtanP1 * (q11EdgeS003G022082P05AtanDown ^ 2)) = q11EdgeS003G022082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05AtanDown ^ 2) 1 q11EdgeS003G022082P05AtanP1 q11EdgeS003G022082P05AtanP2 q11EdgeS003G022082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0fc8677fc48344ba : q11EdgeS003G022082P05AtanP3 = N3.frac (22403376732849237309683094858586611394286908790013789461883049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanP3_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP3 = N3.frac (22403376732849237309683094858586611394286908790013789461883049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0fc8677fc48344ba
  have hBridge2 : q11EdgeS003G022082P05AtanP2 = N3.frac (79471056749546566103914251139429201738801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd22e9d96752d25c
  have hBridge3 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge10 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79471056749546566103914251139429201738801 : Int) * (281906113359654841849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22403376732849237309683094858586611394286908790013789461883049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05AtanP2 * (q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (22403376732849237309683094858586611394286908790013789461883049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22403376732849237309683094858586611394286908790013789461883049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22403376732849237309683094858586611394286908790013789461883049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P05AtanP2 * (q11EdgeS003G022082P05AtanDown ^ 2)) = q11EdgeS003G022082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05AtanDown ^ 2) 2 q11EdgeS003G022082P05AtanP2 q11EdgeS003G022082P05AtanP3 q11EdgeS003G022082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff4bcab9a247e8cb : q11EdgeS003G022082P05AtanP4 = N3.frac (6315648860889650820723797301168780009678765604459400166603309403621267801828917601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanP4_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP4 = N3.frac (6315648860889650820723797301168780009678765604459400166603309403621267801828917601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff4bcab9a247e8cb
  have hBridge2 : q11EdgeS003G022082P05AtanP3 = N3.frac (22403376732849237309683094858586611394286908790013789461883049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0fc8677fc48344ba
  have hBridge3 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge10 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22403376732849237309683094858586611394286908790013789461883049 : Int) * (281906113359654841849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6315648860889650820723797301168780009678765604459400166603309403621267801828917601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05AtanP3 * (q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (6315648860889650820723797301168780009678765604459400166603309403621267801828917601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6315648860889650820723797301168780009678765604459400166603309403621267801828917601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6315648860889650820723797301168780009678765604459400166603309403621267801828917601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P05AtanP3 * (q11EdgeS003G022082P05AtanDown ^ 2)) = q11EdgeS003G022082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05AtanDown ^ 2) 3 q11EdgeS003G022082P05AtanP3 q11EdgeS003G022082P05AtanP4 q11EdgeS003G022082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_73f08ca3336a1ca9 : q11EdgeS003G022082P05AtanP5 = N3.frac (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanP5_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP5 = N3.frac (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73f08ca3336a1ca9
  have hBridge2 : q11EdgeS003G022082P05AtanP4 = N3.frac (6315648860889650820723797301168780009678765604459400166603309403621267801828917601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff4bcab9a247e8cb
  have hBridge3 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge10 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6315648860889650820723797301168780009678765604459400166603309403621267801828917601 : Int) * (281906113359654841849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05AtanP4 * (q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P05AtanP4 * (q11EdgeS003G022082P05AtanDown ^ 2)) = q11EdgeS003G022082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05AtanDown ^ 2) 4 q11EdgeS003G022082P05AtanP4 q11EdgeS003G022082P05AtanP5 q11EdgeS003G022082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6832fd0bdb2353be : q11EdgeS003G022082P05AtanP6 = N3.frac (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanP6_exact : (q11EdgeS003G022082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P05AtanP6 = N3.frac (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6832fd0bdb2353be
  have hBridge2 : q11EdgeS003G022082P05AtanP5 = N3.frac (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73f08ca3336a1ca9
  have hBridge3 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16790059957 : Int) * (-16790059957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (281906113359654841849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P05AtanDown ^ 2) = (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanDown) := pow_two q11EdgeS003G022082P05AtanDown
  have hBridge10 : (q11EdgeS003G022082P05AtanDown ^ 2) = N3.frac (281906113359654841849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1780420023717732877034589911140631499543233787428534100044077822972337225225066031054850145742507484249 : Int) * (281906113359654841849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P05AtanP5 * (q11EdgeS003G022082P05AtanDown ^ 2)) = N3.frac (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P05AtanP5 * (q11EdgeS003G022082P05AtanDown ^ 2)) = q11EdgeS003G022082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P05AtanDown ^ 2) 5 q11EdgeS003G022082P05AtanP5 q11EdgeS003G022082P05AtanP6 q11EdgeS003G022082P05AtanP5_exact hBridge19
def q11EdgeS003G022082P05AtanSeries : QI := ⟨((-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383 : Rat) / (4095 * 2 ^ 507)), ((-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS003G022082P05AtanShifted : QI := ⟨((35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777 : Rat) / (390529632568359375 * 2 ^ 507)), ((35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS003G022082P05AtanPositive : QI := ⟨((221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721 : Rat) / (390529632568359375 * 2 ^ 507)), ((221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS003G022082P05AtanValue : QI := ⟨((1491321622657 : Rat) / 1099511627776), ((1491321622659 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2e278fad438ccb7a : q11EdgeS003G022082P05AtanSeries.lo = N3.frac (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_797012effefe1251 : q11EdgeS003G022082P05AtanSeries.hi = N3.frac (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanSeries_exact : atser q11EdgeS003G022082P05AtanRatio = q11EdgeS003G022082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P05AtanRatio q11EdgeS003G022082P05AtanDown q11EdgeS003G022082P05AtanUp q11EdgeS003G022082P05AtanH0 q11EdgeS003G022082P05AtanP6 q11EdgeS003G022082P05AtanSeries
    q11EdgeS003G022082P05AtanDown_exact q11EdgeS003G022082P05AtanUp_exact q11EdgeS003G022082P05AtanH0_exact q11EdgeS003G022082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P05AtanDown = N3.frac (-16790059957) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082P05AtanUp = N3.frac (-33580119913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P05AtanH0 = N3.frac (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed08b1469e2c81a3
  have hBridge7 : q11EdgeS003G022082P05AtanP6 = N3.frac (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6832fd0bdb2353be
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16790059957 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16790059956 rfl
  have hBridge11 : q11EdgeS003G022082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-16790059957 : Int) * (794097608361515670520368227950152506919022477508158713252793483751388467804274715598091566157397344474869851959164256407 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-13332946456100152639432039937000903798464244741192668752186373089924717656432136615791080510558733512805647494166081780684851394499 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanH0) = N3.frac (-13332946456100152639432039937000903798464244741192668752186373089924717656432136615791080510558733512805647494166081780684851394499) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P05AtanDown) = N3.frac (16790059957) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16790059957) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16790059957 : Int) * (501911289033970566592122255305374020995449097630455776987021823884890047038568078823226711213368035569460444061272953536401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) = N3.frac (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) / (13 : Rat)) = N3.frac (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-13332946456100152639432039937000903798464244741192668752186373089924717656432136615791080510558733512805647494166081780684851394499 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanH0) - (((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) / (13 : Rat))) = N3.frac (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-13332946456100152639432039937000903798464244741192668752186373089924717656432136615791080510558733512805647494166081780684851394499 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8427120635975522422854993830451291156823767173356899124849117233894798556130108334868278485476373537118549493928617471618647971994757 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-52385265472536237967531256713176971788002793259015958364148011366814461098342686244006805882610224770209821893662611438491653219310242009932741818431760473 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanH0) + (((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) / (13 : Rat))) = N3.frac (-52385265472536237967531256713176971788002793259015958364148011366814461098342686244006805882610224770209821893662611438491653219310242009932741818431760473) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33580119913 : Int) * 549755813888 - (-16790059957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G022082P05AtanUp - q11EdgeS003G022082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-52385265472536237967531256713176971788002793259015958364148011366814461098342686244006805882610224770209821893662611438491653219310242009932741818431760473 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanH0) + (((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P05AtanUp - q11EdgeS003G022082P05AtanDown)) = N3.frac (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P05AtanSeries.lo = N3.frac (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e278fad438ccb7a
  have hBridge53 : q11EdgeS003G022082P05AtanSeries.hi = N3.frac (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_797012effefe1251
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanH0) - (((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) / (13 : Rat))) = q11EdgeS003G022082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P05AtanDown * q11EdgeS003G022082P05AtanH0) + (((-q11EdgeS003G022082P05AtanDown) * q11EdgeS003G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P05AtanUp - q11EdgeS003G022082P05AtanDown)) = q11EdgeS003G022082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_62b866a97cb38a01 : q11EdgeS003G022082P05AtanShifted.lo = N3.frac (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74cdfed023300056 : q11EdgeS003G022082P05AtanShifted.hi = N3.frac (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanShifted_exact : atanS q11EdgeS003G022082P05AtanReduced = q11EdgeS003G022082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P05AtanReduced q11EdgeS003G022082P05AtanRatio q11EdgeS003G022082P05AtanIndex q11EdgeS003G022082P05AtanSeries q11EdgeS003G022082P05AtanShifted
    q11EdgeS003G022082P05AtanIndex_exact q11EdgeS003G022082P05AtanRatio_exact q11EdgeS003G022082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P05AtanSeries.lo = N3.frac (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e278fad438ccb7a
  have hBridge9 : q11EdgeS003G022082P05AtanSeries.hi = N3.frac (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_797012effefe1251
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-52385265472536237972840342713841550914401439372200271792946984686029307546997630101360528972972193021176837339512726766876339400485271017052490040788457383 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P05AtanSeries.lo) = N3.frac (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-52385265470975744765194344092631605496986800092262966494737237823996071480463548393608009469720496560731672525754958693991877813944414439082316338899380313 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P05AtanSeries.hi) = N3.frac (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P05AtanShifted.lo = N3.frac (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62b866a97cb38a01
  have hBridge21 : q11EdgeS003G022082P05AtanShifted.hi = N3.frac (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74cdfed023300056
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P05AtanSeries.lo) = q11EdgeS003G022082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P05AtanSeries.hi) = q11EdgeS003G022082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_caccaabc7537be7e : q11EdgeS003G022082P05AtanPositive.lo = N3.frac (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb305553e84c6c6f : q11EdgeS003G022082P05AtanPositive.hi = N3.frac (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P05AtanPositive_exact : atanP q11EdgeS003G022082P05AtanMagnitude = q11EdgeS003G022082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P05AtanMagnitude q11EdgeS003G022082P05AtanReduced q11EdgeS003G022082P05AtanShifted q11EdgeS003G022082P05AtanPositive
    q11EdgeS003G022082P05AtanReduced_exact q11EdgeS003G022082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P05AtanMagnitude = N3.frac (3775622005543595405677) (822315876725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (822315876725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822315876724999999999 rfl
  have hInt7 : (1 : Int) * 822315876725000000000 < (3775622005543595405677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2953306128818595405676 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P05AtanShifted.lo = N3.frac (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62b866a97cb38a01
  have hBridge24 : q11EdgeS003G022082P05AtanShifted.hi = N3.frac (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74cdfed023300056
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (35089905576075352546068519519621755025629979837501791957386340841140436925703568259373105536046309363250341682674789970079457692822064837838594805019615837071388471795959 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P05AtanShifted.hi) = N3.frac (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (35089905575926532316435420968512476455208106143757550811159315136590542426244758815445811903090887449166823223646082473540448682960551666489016296998141032646562292096777 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P05AtanShifted.lo) = N3.frac (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P05AtanPositive.lo = N3.frac (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_caccaabc7537be7e
  have hBridge46 : q11EdgeS003G022082P05AtanPositive.hi = N3.frac (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb305553e84c6c6f
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P05AtanShifted.hi) = q11EdgeS003G022082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P05AtanShifted.lo) = q11EdgeS003G022082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P05AtanValue_exact : atanI q11EdgeS003G022082P05AtanArgument = q11EdgeS003G022082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P05AtanArgument q11EdgeS003G022082P05AtanMagnitude q11EdgeS003G022082P05AtanPositive q11EdgeS003G022082P05AtanValue
    q11EdgeS003G022082P05AtanMagnitude_exact q11EdgeS003G022082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P05AtanArgument = N3.frac (3775622005543595405677) (822315876725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (822315876725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822315876724999999999 rfl
  have hInt7 : (0 : Int) * 822315876725000000000 ≤ (3775622005543595405677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3775622005543595405677 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P05AtanPositive.lo = N3.frac (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_caccaabc7537be7e
  have hBridge10 : q11EdgeS003G022082P05AtanPositive.hi = N3.frac (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb305553e84c6c6f
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1491321622657 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46127850045966715401432105376303794708223697732275521304870617574905283542472486460070650094418691017060728675611412495173240378144621259830764280305213814730082532458496 rfl
  have hInt13 : (221938825097536341012757925658216917481133079621082265192469198117850786820131632963644982484415863837729292838785760172079513536977874076036402664558408667361815981907721 : Int) * 1099511627776 < ((1491321622657 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117501721967396333398665695020534810373894822513651606538562953620818201519504348284155314603757304143252759746048237050514560715060953502783741584910786185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P05AtanPositive.lo) = N3.frac (1491321622657) 1099511627776 := root129_rdn_cert (1491321622657 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1491321622659 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46127851862053051161639413452282062382335235591288268444863537735256612927669251033410160865213911269021588571156354308987474287162583890896362797600794748904886457335807 rfl
  have hInt17 : (221938825097685161243209172069393011295555442316810699364106816423630316958807610263550893542681169925533941121305347644420089988947685495114420178045911345599714690932983 : Int) * 1099511627776 ≤ (1491321622659 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117501720151309997638458386944556542699783284654638859398570033460466872134307583710815803832962083891291899850503295236700326806042990871718143067615205251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS003G022082P05AtanPositive.hi) = N3.frac (1491321622659) 1099511627776 := root129_rup_cert (1491321622659 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P05AtanValue.lo = N3.frac (1491321622657) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082P05AtanValue.hi = N3.frac (1491321622659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1491321622657 : Int) * 1099511627776 = (1491321622657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P05AtanPositive.lo) = q11EdgeS003G022082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1491321622659 : Int) * 1099511627776 = (1491321622659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P05AtanPositive.hi) = q11EdgeS003G022082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P05 : EV := ⟨⟨((-235558450173 : Rat) / 549755813888), ((-471116900343 : Rat) / 1099511627776)⟩, ⟨((912650272469 : Rat) / 2199023255552), ((912650272471 : Rat) / 2199023255552)⟩, ⟨((1491321622657 : Rat) / 1099511627776), ((1491321622659 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082P05AtU_exact : edge q11EdgeS003G022082P05U q11EdgeS003G022082Y = q11EdgeS003G022082P05 := by
  refine q11Edge082_exact q11EdgeS003G022082P05U q11EdgeS003G022082Y q11EdgeS003G022082P05LogArgument q11EdgeS003G022082P05AtanArgument q11EdgeS003G022082P05LogValue q11EdgeS003G022082P05AtanValue q11EdgeS003G022082P05
    q11EdgeS003G022082P05LogArgument_exact q11EdgeS003G022082P05AtanArgument_exact q11EdgeS003G022082P05LogValue_exact q11EdgeS003G022082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P05U = N3.frac (3775622005543595405677) (2551578223230983802500) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (2551578223230983802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551578223230983802499 rfl
  have hInt18 : (0 : Int) * 2551578223230983802500 ≤ (3775622005543595405677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3775622005543595405677 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P05LogValue.lo = N3.frac (912650272469) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082P05LogValue.hi = N3.frac (912650272471) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (912650272469 : Int) * (2199023255552 : Int) = (912650272469 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) = N3.frac (912650272469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (912650272471 : Int) * (2199023255552 : Int) = (912650272471 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) = N3.frac (912650272471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P05AtanValue.lo = N3.frac (1491321622657) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082P05AtanValue.hi = N3.frac (1491321622659) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((912650272469 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1286372983083 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1286372983083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3775622005543595405677 : Int) * (-1286372983083 : Int) * (5610979851244985797449330196480000 : Int) = (-4856858142264933985005936043162191 : Int) * 2551578223230983802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4856858142264933985005936043162191) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1491321622657 : Int) * (8767156017570290308514578432 : Int) = (3832304523794189309244765625 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.lo) = N3.frac (3832304523794189309244765625) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4856858142264933985005936043162191 : Int) * 8767156017570290308514578432 + (3832304523794189309244765625 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-2404183247036652827089286043162191 : Int) * 5610979851244985797449330196480000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.lo)) = N3.frac (-2404183247036652827089286043162191) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((912650272471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1286372983081 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1286372983081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3775622005543595405677 : Int) * (-1286372983081 : Int) * (5610979851244985797449330196480000 : Int) = (-4856858142257382740994848852350837 : Int) * 2551578223230983802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4856858142257382740994848852350837) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1491321622659 : Int) * (8767156017570290308514578432 : Int) = (3832304523799328783474296875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.hi) = N3.frac (3832304523799328783474296875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4856858142257382740994848852350837 : Int) * 8767156017570290308514578432 + (3832304523799328783474296875 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-2404183247025812319571298852350837 : Int) * 5610979851244985797449330196480000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.hi)) = N3.frac (-2404183247025812319571298852350837) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-471116900346 : Int) * 5610979851244985797449330196480000 ≤ (-2404183247036652827089286043162191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1338599721588269752577939193462784 rfl
  have hInt80 : (-2404183247036652827089286043162191 : Int) * 1099511627776 < ((-471116900346 : Int)+1) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4272380129656716044871391003017215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.lo))) = N3.frac (-471116900346) 1099511627776 := root129_rdn_cert (-471116900346 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-471116900343 : Int)-1) * 5610979851244985797449330196480000 < (-2404183247025812319571298852350837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2035904086118359925788625483071487 rfl
  have hInt84 : (-2404183247025812319571298852350837 : Int) * 1099511627776 ≤ (-471116900343 : Int) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3575075765126625871660704713408512 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.hi))) = N3.frac (-471116900343) 1099511627776 := root129_rup_cert (-471116900343 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P05.g.lo = N3.frac (-235558450173) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-471116900346 : Int) * 549755813888 = (-235558450173 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.lo))) = q11EdgeS003G022082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P05.g.hi = N3.frac (-471116900343) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-471116900343 : Int) * 1099511627776 = (-471116900343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P05AtanValue.hi))) = q11EdgeS003G022082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P05.l.lo = N3.frac (912650272469) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (912650272469 : Int) * 2199023255552 = (912650272469 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.lo) = q11EdgeS003G022082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P05.l.hi = N3.frac (912650272471) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (912650272471 : Int) * 2199023255552 = (912650272471 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P05LogValue.hi) = q11EdgeS003G022082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P05.a.lo = N3.frac (1491321622657) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1491321622657 : Int) * 1099511627776 = (1491321622657 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082P05AtanValue.lo = q11EdgeS003G022082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P05.a.hi = N3.frac (1491321622659) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1491321622659 : Int) * 1099511627776 = (1491321622659 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082P05AtanValue.hi = q11EdgeS003G022082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P05_exact : edge (q11EdgeS003G022082X - pinnedEdge 5) q11EdgeS003G022082Y = q11EdgeS003G022082P05 := by
  rw [q11EdgeS003G022082P05U_exact]
  exact q11EdgeS003G022082P05AtU_exact

end Li2Lean.P0.Q11Data
end
