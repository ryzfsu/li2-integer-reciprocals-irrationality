/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082P02U : Rat := ((36267234616589401 : Rat) / 19218764272370000)
def q11EdgeS002G033082P02LogArgument : Rat := ((1329843481726638224994658402101301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P02AtanArgument : Rat := ((36267234616589401 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082P02U_exact : q11EdgeS002G033082X - pinnedEdge 2 = q11EdgeS002G033082P02U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (16 : Int) * 19218764272370000) * (19218764272370000 : Int) = (36267234616589401 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 2) = N3.frac (36267234616589401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P02U = N3.frac (36267234616589401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36267234616589401 : Int) * 19218764272370000 = (36267234616589401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 2) = q11EdgeS002G033082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P02LogArgument_exact : q11EdgeS002G033082P02U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P02LogArgument := by
  have hBridge1 : q11EdgeS002G033082P02U = N3.frac (36267234616589401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36267234616589401 : Int) * (36267234616589401 : Int) * (369360900156925575545416900000000 : Int) = (1315312306734740556156157425538801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P02U * q11EdgeS002G033082P02U) = N3.frac (1315312306734740556156157425538801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02U ^ 2) = (q11EdgeS002G033082P02U * q11EdgeS002G033082P02U) := pow_two q11EdgeS002G033082P02U
  have hBridge8 : (q11EdgeS002G033082P02U ^ 2) = N3.frac (1315312306734740556156157425538801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1315312306734740556156157425538801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (1329843481726638224994658402101301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P02U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (1329843481726638224994658402101301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P02LogArgument = N3.frac (1329843481726638224994658402101301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1329843481726638224994658402101301 : Int) * 369360900156925575545416900000000 = (1329843481726638224994658402101301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P02U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P02AtanArgument_exact : q11EdgeS002G033082P02U / q11EdgeS002G033082Y = q11EdgeS002G033082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P02U = N3.frac (36267234616589401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36267234616589401 : Int) * 15375011417896 * (3811977832031250 : Int) = (36267234616589401 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P02U / q11EdgeS002G033082Y) = N3.frac (36267234616589401) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P02AtanArgument = N3.frac (36267234616589401) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36267234616589401 : Int) * 3811977832031250 = (36267234616589401 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082P02U / q11EdgeS002G033082Y) = q11EdgeS002G033082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P02LogK : Int := 2
def q11EdgeS002G033082P02LogDown : Rat := ((989667809085 : Rat) / 1099511627776)
def q11EdgeS002G033082P02LogUp : Rat := ((494833904543 : Rat) / 549755813888)
def q11EdgeS002G033082P02LogY : Rat := ((-109843818691 : Rat) / 2089179436861)
theorem q11EdgeS002G033082P02LogK_exact : logRed q11EdgeS002G033082P02LogArgument = q11EdgeS002G033082P02LogK := by
  have hBridge1 : q11EdgeS002G033082P02LogArgument = N3.frac (1329843481726638224994658402101301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-121711282622949530656835137411299 : Int) * 1329843481726638224994658402101301 + (438208147586688301155409412993239 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P02LogArgument.num = (1329843481726638224994658402101301 : Int) ∧ q11EdgeS002G033082P02LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-121711282622949530656835137411299) (438208147586688301155409412993239) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1329843481726638224994658402101301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1329843481726638224994658402101301 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1329843481726638224994658402101301 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1329843481726638224994658402101301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1329843481726638224994658402101301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P02LogArgument / pow2z (2 : Int)) = N3.frac (1329843481726638224994658402101301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1329843481726638224994658402101301 : Int) * 3 ≤ (4 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1920243957330894533742695193696097 rfl
  have hBridge42 : (q11EdgeS002G033082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt45 : (2 : Int) * 1477443600627702302181667600000000 ≤ (1329843481726638224994658402101301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034643243924510070620640006303903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1329843481726638224994658402101301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G033082P02LogDown_exact : rdn (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK) = q11EdgeS002G033082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogArgument = N3.frac (1329843481726638224994658402101301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1329843481726638224994658402101301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1329843481726638224994658402101301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK) = N3.frac (1329843481726638224994658402101301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989667809085 : Int) * 1477443600627702302181667600000000 ≤ (1329843481726638224994658402101301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687437666398599255746455357336576 rfl
  have hInt18 : (1329843481726638224994658402101301 : Int) * 1099511627776 < ((989667809085 : Int)+1) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790005934229103046435212242663423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK)) = N3.frac (989667809085) 1099511627776 := root129_rdn_cert (989667809085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P02LogDown = N3.frac (989667809085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989667809085 : Int) * 1099511627776 = (989667809085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK)) = q11EdgeS002G033082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P02LogUp_exact : rup (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK) = q11EdgeS002G033082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogArgument = N3.frac (1329843481726638224994658402101301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1329843481726638224994658402101301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1329843481726638224994658402101301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK) = N3.frac (1329843481726638224994658402101301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989667809086 : Int)-1) * 1477443600627702302181667600000000 < (1329843481726638224994658402101301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687437666398599255746455357336575 rfl
  have hInt18 : (1329843481726638224994658402101301 : Int) * 1099511627776 ≤ (989667809086 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790005934229103046435212242663424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK)) = N3.frac (989667809086) 1099511627776 := root129_rup_cert (989667809086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P02LogUp = N3.frac (494833904543) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989667809086 : Int) * 549755813888 = (494833904543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P02LogArgument / pow2z q11EdgeS002G033082P02LogK)) = q11EdgeS002G033082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P02LogY_exact : logCoordinate q11EdgeS002G033082P02LogDown = q11EdgeS002G033082P02LogY := by
  have hBridge1 : q11EdgeS002G033082P02LogDown = N3.frac (989667809085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((989667809085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-109843818691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P02LogDown - (1 : Rat)) = N3.frac (-109843818691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((989667809085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2089179436861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P02LogDown + (1 : Rat)) = N3.frac (2089179436861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-109843818691 : Int) * 1099511627776 * (2089179436861 : Int) = (-109843818691 : Int) * 1099511627776 * (2089179436861 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P02LogDown - (1 : Rat)) / (q11EdgeS002G033082P02LogDown + (1 : Rat))) = N3.frac (-109843818691) (2089179436861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P02LogDown = ((q11EdgeS002G033082P02LogDown - (1 : Rat)) / (q11EdgeS002G033082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P02LogDown = N3.frac (-109843818691) (2089179436861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt23 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-109843818691 : Int) * 2089179436861 = (-109843818691 : Int) * 2089179436861 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P02LogDown = q11EdgeS002G033082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P02LogH0 : Rat := ((5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468 : Rat) / 5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465)
def q11EdgeS002G033082P02LogH1 : Rat := ((419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763 : Rat) / 1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665)
def q11EdgeS002G033082P02LogH2 : Rat := ((57735938811480650665672497209355356160728757383466120456748500139202461929568 : Rat) / 288109576661035474783630473234066554021428012317742929489274203456153205832865)
def q11EdgeS002G033082P02LogH3 : Rat := ((1890048894196974798477133781059214323597483032619679 : Rat) / 13201892888747096636766249546109805071720227893305413)
def q11EdgeS002G033082P02LogH4 : Rat := ((48119968893972887469447860 : Rat) / 432102401220881663467798779)
def q11EdgeS002G033082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P02LogP1 : Rat := ((12065664504621280953481 : Rat) / 4364670719402845085533321)
def q11EdgeS002G033082P02LogP2 : Rat := ((145580259938077901111239943900006260486017361 : Rat) / 19050350488812549259402957497993946712439001289041)
def q11EdgeS002G033082P02LogP3 : Rat := ((1756522574908406012127050810962103244316286300182076064510399383641 : Rat) / 83148506972881810904366658942010549501133625488526097976702511819957635161)
def q11EdgeS002G033082P02LogP4 : Rat := ((21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321 : Rat) / 362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681)
def q11EdgeS002G033082P02LogP5 : Rat := ((255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401 : Rat) / 1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601)
def q11EdgeS002G033082P02LogP6 : Rat := ((3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881 : Rat) / 6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921)
theorem q11EdgeS002G033082P02LogH6_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 6 0 = q11EdgeS002G033082P02LogH6 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P02LogH5_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 5 1 = q11EdgeS002G033082P02LogH5 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12065664504621280953481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4364670719402845085533321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH6)) = q11EdgeS002G033082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 5 0 q11EdgeS002G033082P02LogH6 q11EdgeS002G033082P02LogH5 q11EdgeS002G033082P02LogH6_exact hBridge32
theorem q11EdgeS002G033082P02LogH4_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 4 2 = q11EdgeS002G033082P02LogH4 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH4 = N3.frac (48119968893972887469447860) (432102401220881663467798779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48011377913431295940866531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12065664504621280953481 : Int) * (1 : Int) * (48011377913431295940866531 : Int) = (12065664504621280953481 : Int) * 4364670719402845085533321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH5) = N3.frac (12065664504621280953481) (48011377913431295940866531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48011377913431295940866531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432102401220881663467798779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48011377913431295940866531 + (12065664504621280953481 : Int) * 9) * (432102401220881663467798779 : Int) = (48119968893972887469447860 : Int) * 9 * 48011377913431295940866531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH5)) = N3.frac (48119968893972887469447860) (432102401220881663467798779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432102401220881663467798779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432102401220881663467798779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48119968893972887469447860 : Int) * 432102401220881663467798779 = (48119968893972887469447860 : Int) * 432102401220881663467798779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH5)) = q11EdgeS002G033082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 4 1 q11EdgeS002G033082P02LogH5 q11EdgeS002G033082P02LogH4 q11EdgeS002G033082P02LogH5_exact hBridge32
theorem q11EdgeS002G033082P02LogH3_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 3 3 = q11EdgeS002G033082P02LogH3 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH3 = N3.frac (1890048894196974798477133781059214323597483032619679) (13201892888747096636766249546109805071720227893305413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P02LogH4 = N3.frac (48119968893972887469447860) (432102401220881663467798779) := rfl
  have hInt19 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432102401220881663467798779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1885984698392442376680892792301400724531461127615059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12065664504621280953481 : Int) * (48119968893972887469447860 : Int) * (1885984698392442376680892792301400724531461127615059 : Int) = (580599400647488828034426965401942723717415000660 : Int) * 4364670719402845085533321 * 432102401220881663467798779 := rfl
  have hBridge23 : ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH4) = N3.frac (580599400647488828034426965401942723717415000660) (1885984698392442376680892792301400724531461127615059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1885984698392442376680892792301400724531461127615059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13201892888747096636766249546109805071720227893305413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1885984698392442376680892792301400724531461127615059 + (580599400647488828034426965401942723717415000660 : Int) * 7) * (13201892888747096636766249546109805071720227893305413 : Int) = (1890048894196974798477133781059214323597483032619679 : Int) * 7 * 1885984698392442376680892792301400724531461127615059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH4)) = N3.frac (1890048894196974798477133781059214323597483032619679) (13201892888747096636766249546109805071720227893305413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13201892888747096636766249546109805071720227893305413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13201892888747096636766249546109805071720227893305413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1890048894196974798477133781059214323597483032619679 : Int) * 13201892888747096636766249546109805071720227893305413 = (1890048894196974798477133781059214323597483032619679 : Int) * 13201892888747096636766249546109805071720227893305413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH4)) = q11EdgeS002G033082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 3 2 q11EdgeS002G033082P02LogH4 q11EdgeS002G033082P02LogH3 q11EdgeS002G033082P02LogH4_exact hBridge32
theorem q11EdgeS002G033082P02LogH2_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 2 4 = q11EdgeS002G033082P02LogH2 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH2 = N3.frac (57735938811480650665672497209355356160728757383466120456748500139202461929568) (288109576661035474783630473234066554021428012317742929489274203456153205832865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P02LogH3 = N3.frac (1890048894196974798477133781059214323597483032619679) (13201892888747096636766249546109805071720227893305413) := rfl
  have hInt19 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13201892888747096636766249546109805071720227893305413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57621915332207094956726094646813310804285602463548585897854840691230641166573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12065664504621280953481 : Int) * (1890048894196974798477133781059214323597483032619679 : Int) * (57621915332207094956726094646813310804285602463548585897854840691230641166573 : Int) = (22804695854711141789280512508409071288630983983506911778731889594364152599 : Int) * 4364670719402845085533321 * 13201892888747096636766249546109805071720227893305413 := rfl
  have hBridge23 : ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH3) = N3.frac (22804695854711141789280512508409071288630983983506911778731889594364152599) (57621915332207094956726094646813310804285602463548585897854840691230641166573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57621915332207094956726094646813310804285602463548585897854840691230641166573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288109576661035474783630473234066554021428012317742929489274203456153205832865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57621915332207094956726094646813310804285602463548585897854840691230641166573 + (22804695854711141789280512508409071288630983983506911778731889594364152599 : Int) * 5) * (288109576661035474783630473234066554021428012317742929489274203456153205832865 : Int) = (57735938811480650665672497209355356160728757383466120456748500139202461929568 : Int) * 5 * 57621915332207094956726094646813310804285602463548585897854840691230641166573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH3)) = N3.frac (57735938811480650665672497209355356160728757383466120456748500139202461929568) (288109576661035474783630473234066554021428012317742929489274203456153205832865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288109576661035474783630473234066554021428012317742929489274203456153205832865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288109576661035474783630473234066554021428012317742929489274203456153205832865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57735938811480650665672497209355356160728757383466120456748500139202461929568 : Int) * 288109576661035474783630473234066554021428012317742929489274203456153205832865 = (57735938811480650665672497209355356160728757383466120456748500139202461929568 : Int) * 288109576661035474783630473234066554021428012317742929489274203456153205832865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH3)) = q11EdgeS002G033082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 2 3 q11EdgeS002G033082P02LogH3 q11EdgeS002G033082P02LogH2 q11EdgeS002G033082P02LogH3_exact hBridge32
theorem q11EdgeS002G033082P02LogH1_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 1 5 = q11EdgeS002G033082P02LogH1 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH1 = N3.frac (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763) (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P02LogH2 = N3.frac (57735938811480650665672497209355356160728757383466120456748500139202461929568) (288109576661035474783630473234066554021428012317742929489274203456153205832865) := rfl
  have hInt19 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (288109576661035474783630473234066554021428012317742929489274203456153205832865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12065664504621280953481 : Int) * (57735938811480650665672497209355356160728757383466120456748500139202461929568 : Int) * (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) = (696622467558668273534545993422909263973089294082606995956594795446842911160500332428776610106426208 : Int) * 4364670719402845085533321 * 288109576661035474783630473234066554021428012317742929489274203456153205832865 := rfl
  have hBridge23 : ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH2) = N3.frac (696622467558668273534545993422909263973089294082606995956594795446842911160500332428776610106426208) (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 + (696622467558668273534545993422909263973089294082606995956594795446842911160500332428776610106426208 : Int) * 3) * (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) = (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763 : Int) * 3 * 1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH2)) = N3.frac (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763) (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763 : Int) * 1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 = (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763 : Int) * 1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH2)) = q11EdgeS002G033082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 1 4 q11EdgeS002G033082P02LogH2 q11EdgeS002G033082P02LogH1 q11EdgeS002G033082P02LogH2_exact hBridge32
theorem q11EdgeS002G033082P02LogH0_exact : hsum (q11EdgeS002G033082P02LogY ^ 2) 0 6 = q11EdgeS002G033082P02LogH0 := by
  have hBridge1 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt2 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge6 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge8 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P02LogH0 = N3.frac (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468) (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P02LogH1 = N3.frac (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763) (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665) := rfl
  have hInt19 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12065664504621280953481 : Int) * (419864433544882285627320721527593108157375388425985525866590243723009225529305971271807803478944557763 : Int) * (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) = (5065943392575406860157477429581597221743528999021644530990030762508921595956041016224901731086044608344981688306532520423003 : Int) * 4364670719402845085533321 * 1257503433231970852061358526602510596680206897395708756611900946782687147854436412818137080606514394665 := rfl
  have hBridge23 : ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH1) = N3.frac (5065943392575406860157477429581597221743528999021644530990030762508921595956041016224901731086044608344981688306532520423003) (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 + (5065943392575406860157477429581597221743528999021644530990030762508921595956041016224901731086044608344981688306532520423003 : Int) * 1) * (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) = (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468 : Int) * 1 * 5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH1)) = N3.frac (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468) (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468 : Int) * 5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 = (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468 : Int) * 5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P02LogY ^ 2) * q11EdgeS002G033082P02LogH1)) = q11EdgeS002G033082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 0 5 q11EdgeS002G033082P02LogH1 q11EdgeS002G033082P02LogH0 q11EdgeS002G033082P02LogH1_exact hBridge32
theorem q11EdgeS002G033082P02LogP0_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P02LogP0 := by
  have hBridge1 : q11EdgeS002G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P02LogP1_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P02LogP1 := by
  have hBridge1 : q11EdgeS002G033082P02LogP1 = N3.frac (12065664504621280953481) (4364670719402845085533321) := rfl
  have hBridge2 : q11EdgeS002G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt4 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge8 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge10 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12065664504621280953481 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 1 * 4364670719402845085533321 := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogP0 * (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12065664504621280953481 : Int) * 4364670719402845085533321 = (12065664504621280953481 : Int) * 4364670719402845085533321 := rfl
  have hBridge19 : (q11EdgeS002G033082P02LogP0 * (q11EdgeS002G033082P02LogY ^ 2)) = q11EdgeS002G033082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 0 q11EdgeS002G033082P02LogP0 q11EdgeS002G033082P02LogP1 q11EdgeS002G033082P02LogP0_exact hBridge19
theorem q11EdgeS002G033082P02LogP2_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P02LogP2 := by
  have hBridge1 : q11EdgeS002G033082P02LogP2 = N3.frac (145580259938077901111239943900006260486017361) (19050350488812549259402957497993946712439001289041) := rfl
  have hBridge2 : q11EdgeS002G033082P02LogP1 = N3.frac (12065664504621280953481) (4364670719402845085533321) := rfl
  have hBridge3 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt4 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge8 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge10 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge9.trans hBridge8
  have hInt11 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19050350488812549259402957497993946712439001289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12065664504621280953481 : Int) * (12065664504621280953481 : Int) * (19050350488812549259402957497993946712439001289041 : Int) = (145580259938077901111239943900006260486017361 : Int) * 4364670719402845085533321 * 4364670719402845085533321 := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogP1 * (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (145580259938077901111239943900006260486017361) (19050350488812549259402957497993946712439001289041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19050350488812549259402957497993946712439001289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19050350488812549259402957497993946712439001289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145580259938077901111239943900006260486017361 : Int) * 19050350488812549259402957497993946712439001289041 = (145580259938077901111239943900006260486017361 : Int) * 19050350488812549259402957497993946712439001289041 := rfl
  have hBridge19 : (q11EdgeS002G033082P02LogP1 * (q11EdgeS002G033082P02LogY ^ 2)) = q11EdgeS002G033082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 1 q11EdgeS002G033082P02LogP1 q11EdgeS002G033082P02LogP2 q11EdgeS002G033082P02LogP1_exact hBridge19
theorem q11EdgeS002G033082P02LogP3_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P02LogP3 := by
  have hBridge1 : q11EdgeS002G033082P02LogP3 = N3.frac (1756522574908406012127050810962103244316286300182076064510399383641) (83148506972881810904366658942010549501133625488526097976702511819957635161) := rfl
  have hBridge2 : q11EdgeS002G033082P02LogP2 = N3.frac (145580259938077901111239943900006260486017361) (19050350488812549259402957497993946712439001289041) := rfl
  have hBridge3 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt4 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge8 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge10 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge9.trans hBridge8
  have hInt11 : (19050350488812549259402957497993946712439001289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83148506972881810904366658942010549501133625488526097976702511819957635161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145580259938077901111239943900006260486017361 : Int) * (12065664504621280953481 : Int) * (83148506972881810904366658942010549501133625488526097976702511819957635161 : Int) = (1756522574908406012127050810962103244316286300182076064510399383641 : Int) * 19050350488812549259402957497993946712439001289041 * 4364670719402845085533321 := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogP2 * (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (1756522574908406012127050810962103244316286300182076064510399383641) (83148506972881810904366658942010549501133625488526097976702511819957635161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83148506972881810904366658942010549501133625488526097976702511819957635161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83148506972881810904366658942010549501133625488526097976702511819957635161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1756522574908406012127050810962103244316286300182076064510399383641 : Int) * 83148506972881810904366658942010549501133625488526097976702511819957635161 = (1756522574908406012127050810962103244316286300182076064510399383641 : Int) * 83148506972881810904366658942010549501133625488526097976702511819957635161 := rfl
  have hBridge19 : (q11EdgeS002G033082P02LogP2 * (q11EdgeS002G033082P02LogY ^ 2)) = q11EdgeS002G033082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 2 q11EdgeS002G033082P02LogP2 q11EdgeS002G033082P02LogP3 q11EdgeS002G033082P02LogP2_exact hBridge19
theorem q11EdgeS002G033082P02LogP4_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P02LogP4 := by
  have hBridge1 : q11EdgeS002G033082P02LogP4 = N3.frac (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321) (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681) := rfl
  have hBridge2 : q11EdgeS002G033082P02LogP3 = N3.frac (1756522574908406012127050810962103244316286300182076064510399383641) (83148506972881810904366658942010549501133625488526097976702511819957635161) := rfl
  have hBridge3 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt4 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge8 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge10 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge9.trans hBridge8
  have hInt11 : (83148506972881810904366658942010549501133625488526097976702511819957635161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1756522574908406012127050810962103244316286300182076064510399383641 : Int) * (12065664504621280953481 : Int) * (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 : Int) = (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321 : Int) * 83148506972881810904366658942010549501133625488526097976702511819957635161 * 4364670719402845085533321 := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogP3 * (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321) (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321 : Int) * 362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 = (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321 : Int) * 362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 := rfl
  have hBridge19 : (q11EdgeS002G033082P02LogP3 * (q11EdgeS002G033082P02LogY ^ 2)) = q11EdgeS002G033082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 3 q11EdgeS002G033082P02LogP3 q11EdgeS002G033082P02LogP4 q11EdgeS002G033082P02LogP3_exact hBridge19
theorem q11EdgeS002G033082P02LogP5_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P02LogP5 := by
  have hBridge1 : q11EdgeS002G033082P02LogP5 = N3.frac (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401) (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601) := rfl
  have hBridge2 : q11EdgeS002G033082P02LogP4 = N3.frac (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321) (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681) := rfl
  have hBridge3 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt4 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge8 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge10 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge9.trans hBridge8
  have hInt11 : (362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21193612083638329491891546241486030180877325151794349755105237983325780973572595193404321 : Int) * (12065664504621280953481 : Int) * (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 : Int) = (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401 : Int) * 362915853746600534505442576220060778262685973274374821533016146257629768500558849298163659626699681 * 4364670719402845085533321 := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogP4 * (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401) (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401 : Int) * 1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 = (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401 : Int) * 1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 := rfl
  have hBridge19 : (q11EdgeS002G033082P02LogP4 * (q11EdgeS002G033082P02LogY ^ 2)) = q11EdgeS002G033082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 4 q11EdgeS002G033082P02LogP4 q11EdgeS002G033082P02LogP5 q11EdgeS002G033082P02LogP4_exact hBridge19
theorem q11EdgeS002G033082P02LogP6_exact : (q11EdgeS002G033082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P02LogP6 := by
  have hBridge1 : q11EdgeS002G033082P02LogP6 = N3.frac (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881) (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921) := rfl
  have hBridge2 : q11EdgeS002G033082P02LogP5 = N3.frac (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401) (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601) := rfl
  have hBridge3 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hInt4 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge8 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge10 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge9.trans hBridge8
  have hInt11 : (1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255715013042267658847201449769853028672438084371588505211334019393766600462691482674929681214651658153225391401 : Int) * (12065664504621280953481 : Int) * (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 : Int) = (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881 : Int) * 1584008200454872666889601865383506170526463660959337254131863464579888654857474744796431943602046044140115481377688985570601 * 4364670719402845085533321 := rfl
  have hBridge15 : (q11EdgeS002G033082P02LogP5 * (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881) (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881 : Int) * 6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 = (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881 : Int) * 6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 := rfl
  have hBridge19 : (q11EdgeS002G033082P02LogP5 * (q11EdgeS002G033082P02LogY ^ 2)) = q11EdgeS002G033082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02LogY ^ 2) 5 q11EdgeS002G033082P02LogP5 q11EdgeS002G033082P02LogP6 q11EdgeS002G033082P02LogP5_exact hBridge19
def q11EdgeS002G033082P02LogPositive : QI := ⟨((352130230559 : Rat) / 274877906944), ((704260461119 : Rat) / 549755813888)⟩
theorem q11EdgeS002G033082P02LogPositive_exact : logPos q11EdgeS002G033082P02LogArgument q11EdgeS002G033082P02LogK = q11EdgeS002G033082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P02LogArgument q11EdgeS002G033082P02LogK q11EdgeS002G033082P02LogDown q11EdgeS002G033082P02LogUp q11EdgeS002G033082P02LogY q11EdgeS002G033082P02LogH0 q11EdgeS002G033082P02LogP6 q11EdgeS002G033082P02LogPositive
    q11EdgeS002G033082P02LogDown_exact q11EdgeS002G033082P02LogUp_exact q11EdgeS002G033082P02LogY_exact q11EdgeS002G033082P02LogH0_exact q11EdgeS002G033082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02LogDown = N3.frac (989667809085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P02LogUp = N3.frac (494833904543) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082P02LogY = N3.frac (-109843818691) (2089179436861) := rfl
  have hBridge7 : q11EdgeS002G033082P02LogH0 = N3.frac (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468) (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465) := rfl
  have hBridge8 : q11EdgeS002G033082P02LogP6 = N3.frac (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881) (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (989667809085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989667809084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2089179436861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089179436860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-109843818691 : Int) * 1 < (0 : Int) * 2089179436861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109843818690 rfl
  have hBridge16 : q11EdgeS002G033082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082P02LogY) = N3.frac (109843818691) (2089179436861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-109843818691) (2089179436861))
  have hInt18 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-109843818691 : Int) * (5493654357968709197632627940983430478095940114223125230097896935531823110677106031735861586312175587553845124661998867522555468 : Int) * (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) = (-603443973247736904156062469975244585671173892809918798094261047166962093429899661194576472089546262565020960073266896261794911179982652388 : Int) * 2089179436861 * 5488588414576133790772470463553848880874196585224103585566906904769314189081149990719636684581089542945500142973692335002132465 := rfl
  have hBridge22 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0) = N3.frac (-603443973247736904156062469975244585671173892809918798094261047166962093429899661194576472089546262565020960073266896261794911179982652388) (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-603443973247736904156062469975244585671173892809918798094261047166962093429899661194576472089546262565020960073266896261794911179982652388 : Int) * (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) = (-1206887946495473808312124939950489171342347785619837596188522094333924186859799322389152944179092525130041920146533792523589822359965304776 : Int) * 1 * 11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) = N3.frac (-1206887946495473808312124939950489171342347785619837596188522094333924186859799322389152944179092525130041920146533792523589822359965304776) (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14443905996489220162345494199203196590563391713456136989128004274208421609972714468859797196216711659958086660302879329808043249516132915971064408468804470543981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109843818691 : Int) * (3085371556162856810142166493868453599351430255402880538106129527511294407040378057937462965451476021223779954543266068869112698416881 : Int) * (14443905996489220162345494199203196590563391713456136989128004274208421609972714468859797196216711659958086660302879329808043249516132915971064408468804470543981 : Int) = (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * 2089179436861 * 6913674211819375129044211123039280582707483212918717405375125752568645490444656426144789993666224979734802900267114266521077257071702000819583495921 := rfl
  have hBridge32 : ((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) = N3.frac (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771) (14443905996489220162345494199203196590563391713456136989128004274208421609972714468859797196216711659958086660302879329808043249516132915971064408468804470543981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2089179436861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-109843818691 : Int) * (-109843818691 : Int) * (4364670719402845085533321 : Int) = (12065664504621280953481 : Int) * 2089179436861 * 2089179436861 := rfl
  have hBridge37 : (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) = N3.frac (12065664504621280953481) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082P02LogY ^ 2) = (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogY) := pow_two q11EdgeS002G033082P02LogY
  have hBridge39 : (q11EdgeS002G033082P02LogY ^ 2) = N3.frac (12065664504621280953481) (4364670719402845085533321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4364670719402845085533321 - (12065664504621280953481 : Int) * 1) * (4364670719402845085533321 : Int) = (4352605054898223804579840 : Int) * 1 * 4364670719402845085533321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2)) = N3.frac (4352605054898223804579840) (4364670719402845085533321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14443905996489220162345494199203196590563391713456136989128004274208421609972714468859797196216711659958086660302879329808043249516132915971064408468804470543981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4364670719402845085533321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14403977366108193381502586629138393496550264560255961818353000171762054093155393347193871832658878944184315362942546905042003815550526738137316824353203279626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4352605054898223804579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * 4364670719402845085533321 * (14403977366108193381502586629138393496550264560255961818353000171762054093155393347193871832658878944184315362942546905042003815550526738137316824353203279626240 : Int) = (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * 14443905996489220162345494199203196590563391713456136989128004274208421609972714468859797196216711659958086660302879329808043249516132915971064408468804470543981 * (4352605054898223804579840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))) = N3.frac (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771) (14403977366108193381502586629138393496550264560255961818353000171762054093155393347193871832658878944184315362942546905042003815550526738137316824353203279626240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14403977366108193381502586629138393496550264560255961818353000171762054093155393347193871832658878944184315362942546905042003815550526738137316824353203279626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * (7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 : Int) = (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * 1 * 14403977366108193381502586629138393496550264560255961818353000171762054093155393347193871832658878944184315362942546905042003815550526738137316824353203279626240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2)))) = N3.frac (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771) (7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G033082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G033082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((494833904543 : Int) * 1099511627776 - (989667809085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082P02LogUp - q11EdgeS002G033082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989667809085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (989667809085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (989667809085 : Int) = (1 : Int) * 1099511627776 * (989667809085 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082P02LogUp - q11EdgeS002G033082P02LogDown) / q11EdgeS002G033082P02LogDown) = N3.frac (1) (989667809085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1206887946495473808312124939950489171342347785619837596188522094333924186859799322389152944179092525130041920146533792523589822359965304776 : Int) * 7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 - (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * 11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365) * (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 : Int) = (-175103552553731290594200806095714634909331639371366289171520910617780087560617452236306252756586188811877484490270282233426597524594188633838723755537356781470629 : Int) * 11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 * 7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) = N3.frac (-175103552553731290594200806095714634909331639371366289171520910617780087560617452236306252756586188811877484490270282233426597524594188633838723755537356781470629) (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-175103552553731290594200806095714634909331639371366289171520910617780087560617452236306252756586188811877484490270282233426597524594188633838723755537356781470629 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720) * (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 : Int) = (203248793867576884105160340298124927646316370872548470186352270646696193448855747260855390028827857509242508152162823466779503085164202561479290693211889510828330618123041513323 : Int) * 1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogK : Rat) * L2.lo)) = N3.frac (203248793867576884105160340298124927646316370872548470186352270646696193448855747260855390028827857509242508152162823466779503085164202561479290693211889510828330618123041513323) (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1206887946495473808312124939950489171342347785619837596188522094333924186859799322389152944179092525130041920146533792523589822359965304776 : Int) * 7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 + (338908993809521367121850746286421580371704860166005832986862208335712119301665641312177375393579129033638953264530739783831134654949639297722771 : Int) * 11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365) * (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 : Int) = (-175103552553731134018245666096843024614286855044596157443875513923085247630277201137307135387059902585930052656712668692230189311392408503854513168804001233550427 : Int) * 11466646053125975997016623041229185629693849095304301922378201494743568372657733812641925944827637733020695863911773538377627262462825792365 * 7201988683054096690751293314569196748275132280127980909176500085881027046577696673596935916329439472092157681471273452521001907775263369068658412176601639813120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) = N3.frac (-175103552553731134018245666096843024614286855044596157443875513923085247630277201137307135387059902585930052656712668692230189311392408503854513168804001233550427) (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989667809085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (332731877157099267112709751133096889770311111341912718003954303967703449551889586320178439334420103610657684883972833506470288139217167650972018642558995759366144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-175103552553731134018245666096843024614286855044596157443875513923085247630277201137307135387059902585930052656712668692230189311392408503854513168804001233550427 : Int) * 989667809085 + (1 : Int) * 1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720) * (332731877157099267112709751133096889770311111341912718003954303967703449551889586320178439334420103610657684883972833506470288139217167650972018642558995759366144 : Int) = (-35020710510410021185862365548924112876996237956877003446660091105557598264013178436284689576727894154449448325166895770050681470330943883236740063903414696237279 : Int) * 1663659385785496335563548755665484448851555556709563590019771519838517247759447931600892196672100518053288424419864167532351440696085838254860093212794978796830720 * 989667809085 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogUp - q11EdgeS002G033082P02LogDown) / q11EdgeS002G033082P02LogDown)) = N3.frac (-35020710510410021185862365548924112876996237956877003446660091105557598264013178436284689576727894154449448325166895770050681470330943883236740063903414696237279) (332731877157099267112709751133096889770311111341912718003954303967703449551889586320178439334420103610657684883972833506470288139217167650972018642558995759366144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (332731877157099267112709751133096889770311111341912718003954303967703449551889586320178439334420103610657684883972833506470288139217167650972018642558995759366144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35020710510410021185862365548924112876996237956877003446660091105557598264013178436284689576727894154449448325166895770050681470330943883236740063903414696237279 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 332731877157099267112709751133096889770311111341912718003954303967703449551889586320178439334420103610657684883972833506470288139217167650972018642558995759366144) * (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 : Int) = (203248793867737214369081724835122251940929021467098816640583872953387479862104868268255887405123482614416766122761044713430176667410906429650956487337680581460688614722772000917 : Int) * 332731877157099267112709751133096889770311111341912718003954303967703449551889586320178439334420103610657684883972833506470288139217167650972018642558995759366144 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogUp - q11EdgeS002G033082P02LogDown) / q11EdgeS002G033082P02LogDown)) + ((q11EdgeS002G033082P02LogK : Rat) * L2.hi)) = N3.frac (203248793867737214369081724835122251940929021467098816640583872953387479862104868268255887405123482614416766122761044713430176667410906429650956487337680581460688614722772000917) (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1408520922236 : Int) * 158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 ≤ (203248793867576884105160340298124927646316370872548470186352270646696193448855747260855390028827857509242508152162823466779503085164202561479290693211889510828330618123041513323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16377647633274510283641706389790342914363119006521257517329725187162462336792955696966429688631685189710000943632175698968640079933498985600582405466993437165620165794120859648 rfl
  have hInt115 : (203248793867576884105160340298124927646316370872548470186352270646696193448855747260855390028827857509242508152162823466779503085164202561479290693211889510828330618123041513323 : Int) * 1099511627776 < ((1408520922236 : Int)+1) * 158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142281275113907986317801465651672025941261609836172413711057298723218592327766211363970707597754854083865631573215832221520808533813700860176938080677547234834379834205879140351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogK : Rat) * L2.lo))) = N3.frac (1408520922236) 1099511627776 := root129_rdn_cert (1408520922236 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1408520922238 : Int)-1) * 158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 < (203248793867737214369081724835122251940929021467098816640583872953387479862104868268255887405123482614416766122761044713430176667410906429650956487337680581460688614722772000917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34003714352049210851762664874434416674724014840766521819755402223755059520351601198849248779844727301526959821854266241393576770250273440531300893992183263705561703167234670591 rfl
  have hInt119 : (203248793867737214369081724835122251940929021467098816640583872953387479862104868268255887405123482614416766122761044713430176667410906429650956487337680581460688614722772000917 : Int) * 1099511627776 ≤ (1408520922238 : Int) * 158658922747182496601443172041462368855624728842693671228387023910381054664559167060937137286386539273575632516848007920489448613747199845777520486144540672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124655208395133285749680507167027952180900714001927149408631621686625995144207565862087888506541811972048672694993741679095871843496926405246219592152357408294438296832765329408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogUp - q11EdgeS002G033082P02LogDown) / q11EdgeS002G033082P02LogDown)) + ((q11EdgeS002G033082P02LogK : Rat) * L2.hi))) = N3.frac (1408520922238) 1099511627776 := root129_rup_cert (1408520922238 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082P02LogPositive.lo = N3.frac (352130230559) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G033082P02LogPositive.hi = N3.frac (704260461119) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1408520922236 : Int) * 274877906944 = (352130230559 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogK : Rat) * L2.lo))) = q11EdgeS002G033082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1408520922238 : Int) * 549755813888 = (704260461119 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082P02LogY * q11EdgeS002G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P02LogY) * q11EdgeS002G033082P02LogP6) / ((1 : Rat) - (q11EdgeS002G033082P02LogY ^ 2))))) + ((q11EdgeS002G033082P02LogUp - q11EdgeS002G033082P02LogDown) / q11EdgeS002G033082P02LogDown)) + ((q11EdgeS002G033082P02LogK : Rat) * L2.hi))) = q11EdgeS002G033082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082P02LogValue : QI := ⟨((352130230559 : Rat) / 274877906944), ((704260461119 : Rat) / 549755813888)⟩
theorem q11EdgeS002G033082P02LogValue_exact : logI q11EdgeS002G033082P02LogArgument = q11EdgeS002G033082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P02LogArgument q11EdgeS002G033082P02LogK q11EdgeS002G033082P02LogPositive q11EdgeS002G033082P02LogValue q11EdgeS002G033082P02LogK_exact q11EdgeS002G033082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02LogArgument = N3.frac (1329843481726638224994658402101301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (1329843481726638224994658402101301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329843481726638224994658402101300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P02LogPositive.lo = N3.frac (352130230559) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G033082P02LogPositive.hi = N3.frac (704260461119) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G033082P02LogValue.lo = N3.frac (352130230559) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G033082P02LogValue.hi = N3.frac (704260461119) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (352130230559 : Int) * 274877906944 = (352130230559 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G033082P02LogPositive.lo = q11EdgeS002G033082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (704260461119 : Int) * 549755813888 = (704260461119 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G033082P02LogPositive.hi = q11EdgeS002G033082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P02AtanMagnitude : Rat := ((36267234616589401 : Rat) / 3811977832031250)
def q11EdgeS002G033082P02AtanReduced : Rat := ((3811977832031250 : Rat) / 36267234616589401)
def q11EdgeS002G033082P02AtanRatio : Rat := ((3811977832031250 : Rat) / 36267234616589401)
def q11EdgeS002G033082P02AtanDown : Rat := ((57783754337 : Rat) / 549755813888)
def q11EdgeS002G033082P02AtanUp : Rat := ((115567508675 : Rat) / 1099511627776)
def q11EdgeS002G033082P02AtanIndex : Nat := 0
theorem q11EdgeS002G033082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P02AtanArgument = q11EdgeS002G033082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P02AtanArgument = N3.frac (36267234616589401) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (36267234616589401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36267234616589401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P02AtanMagnitude = N3.frac (36267234616589401) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36267234616589401 : Int) * 3811977832031250 = (36267234616589401 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082P02AtanArgument = q11EdgeS002G033082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P02AtanMagnitude = q11EdgeS002G033082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P02AtanMagnitude = N3.frac (36267234616589401) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (36267234616589401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32455256784558150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (36267234616589401 : Int) = (3811977832031250 : Int) * 1 * (36267234616589401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P02AtanMagnitude) = N3.frac (3811977832031250) (36267234616589401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P02AtanReduced = N3.frac (3811977832031250) (36267234616589401) := rfl
  have hInt14 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 36267234616589401 = (3811977832031250 : Int) * 36267234616589401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P02AtanMagnitude) = q11EdgeS002G033082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P02AtanIndex_exact : atIdx q11EdgeS002G033082P02AtanReduced = q11EdgeS002G033082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P02AtanReduced = N3.frac (3811977832031250) (36267234616589401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36267234616589401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36267234616589400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3811977832031250 : Int) * 8 < (1 : Int) * 36267234616589401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5771411960339400 rfl
  have hBridge13 : q11EdgeS002G033082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082P02AtanIndex]
theorem q11EdgeS002G033082P02AtanRatio_exact : (q11EdgeS002G033082P02AtanReduced - (q11EdgeS002G033082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P02AtanReduced * ((q11EdgeS002G033082P02AtanIndex : Rat) / 4)) = q11EdgeS002G033082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P02AtanReduced = N3.frac (3811977832031250) (36267234616589401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 1 - (0 : Int) * 36267234616589401) * (36267234616589401 : Int) = (3811977832031250 : Int) * 36267234616589401 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082P02AtanReduced - ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3811977832031250) (36267234616589401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36267234616589401 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082P02AtanReduced * ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P02AtanReduced * ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3811977832031250 : Int) * 1 * (36267234616589401 : Int) = (3811977832031250 : Int) * 36267234616589401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P02AtanReduced - ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P02AtanReduced * ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3811977832031250) (36267234616589401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P02AtanRatio = N3.frac (3811977832031250) (36267234616589401) := rfl
  have hInt35 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36267234616589401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3811977832031250 : Int) * 36267234616589401 = (3811977832031250 : Int) * 36267234616589401 := rfl
  have hBridge38 : ((q11EdgeS002G033082P02AtanReduced - ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P02AtanReduced * ((q11EdgeS002G033082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P02AtanDown_exact : rdn q11EdgeS002G033082P02AtanRatio = q11EdgeS002G033082P02AtanDown := by
  have hBridge1 : q11EdgeS002G033082P02AtanRatio = N3.frac (3811977832031250) (36267234616589401) := rfl
  have hInt2 : 0 < (36267234616589401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115567508674 : Int) * 36267234616589401 ≤ (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8018535636035726 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 < ((115567508674 : Int)+1) * 36267234616589401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28248698980553674 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P02AtanRatio) = N3.frac (115567508674) 1099511627776 := root129_rdn_cert (115567508674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115567508674 : Int) * 549755813888 = (57783754337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P02AtanRatio) = q11EdgeS002G033082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P02AtanUp_exact : rup q11EdgeS002G033082P02AtanRatio = q11EdgeS002G033082P02AtanUp := by
  have hBridge1 : q11EdgeS002G033082P02AtanRatio = N3.frac (3811977832031250) (36267234616589401) := rfl
  have hInt2 : 0 < (36267234616589401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115567508675 : Int)-1) * 36267234616589401 < (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8018535636035725 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 ≤ (115567508675 : Int) * 36267234616589401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28248698980553675 rfl
  have hBridge5 : (rup q11EdgeS002G033082P02AtanRatio) = N3.frac (115567508675) 1099511627776 := root129_rup_cert (115567508675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P02AtanUp = N3.frac (115567508675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115567508675 : Int) * 1099511627776 = (115567508675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P02AtanRatio) = q11EdgeS002G033082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P02AtanH0 : Rat := ((8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G033082P02AtanH1 : Rat := ((9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G033082P02AtanH2 : Rat := ((18981954526965915468560057483195877296593653319808864303800257217693010437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G033082P02AtanH3 : Rat := ((8966040011538147813225636966595941213216093638335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G033082P02AtanH4 : Rat := ((3294495343552721333655863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G033082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P02AtanP1 : Rat := ((3338962265278766309569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G033082P02AtanP2 : Rat := ((11148669008955510601886109482920719540965761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G033082P02AtanP3 : Rat := ((37224985128985270279737965692924789245329701457849753908155667009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G033082P02AtanP4 : Rat := ((124292820671245046933039190786183017745789874043273477782937342992007805648272574309121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G033082P02AtanP5 : Rat := ((415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G033082P02AtanP6 : Rat := ((1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G033082P02AtanH6_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 6 0 = q11EdgeS002G033082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P02AtanH5_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 5 1 = q11EdgeS002G033082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3338962265278766309569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH6)) = q11EdgeS002G033082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P02AtanDown ^ 2) 5 0 q11EdgeS002G033082P02AtanH6 q11EdgeS002G033082P02AtanH5 q11EdgeS002G033082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e95bba8b7cc95cb : q11EdgeS002G033082P02AtanH4 = N3.frac (3294495343552721333655863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanH4_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 4 2 = q11EdgeS002G033082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH4 = N3.frac (3294495343552721333655863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e95bba8b7cc95cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3338962265278766309569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3338962265278766309569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH5) = N3.frac (-3338962265278766309569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3338962265278766309569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294495343552721333655863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH5)) = N3.frac (3294495343552721333655863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294495343552721333655863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294495343552721333655863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH5)) = q11EdgeS002G033082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P02AtanDown ^ 2) 4 1 q11EdgeS002G033082P02AtanH5 q11EdgeS002G033082P02AtanH4 q11EdgeS002G033082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e3e00e7c808f646 : q11EdgeS002G033082P02AtanH3 = N3.frac (8966040011538147813225636966595941213216093638335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanH3_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 3 3 = q11EdgeS002G033082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH3 = N3.frac (8966040011538147813225636966595941213216093638335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e3e00e7c808f646
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P02AtanH4 = N3.frac (3294495343552721333655863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e95bba8b7cc95cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3338962265278766309569 : Int) * (3294495343552721333655863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11000195635259141879951847976579995843569853047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH4) = N3.frac (-11000195635259141879951847976579995843569853047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11000195635259141879951847976579995843569853047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8966040011538147813225636966595941213216093638335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH4)) = N3.frac (8966040011538147813225636966595941213216093638335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8966040011538147813225636966595941213216093638335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8966040011538147813225636966595941213216093638335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH4)) = q11EdgeS002G033082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P02AtanDown ^ 2) 3 2 q11EdgeS002G033082P02AtanH4 q11EdgeS002G033082P02AtanH3 q11EdgeS002G033082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eeaf8bcd76386eba : q11EdgeS002G033082P02AtanH2 = N3.frac (18981954526965915468560057483195877296593653319808864303800257217693010437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanH2_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 2 4 = q11EdgeS002G033082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH2 = N3.frac (18981954526965915468560057483195877296593653319808864303800257217693010437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eeaf8bcd76386eba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P02AtanH3 = N3.frac (8966040011538147813225636966595941213216093638335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e3e00e7c808f646
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3338962265278766309569 : Int) * (8966040011538147813225636966595941213216093638335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-29937269267505470041817153407207451520164150209489445422051986135727615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH3) = N3.frac (-29937269267505470041817153407207451520164150209489445422051986135727615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-29937269267505470041817153407207451520164150209489445422051986135727615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18981954526965915468560057483195877296593653319808864303800257217693010437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH3)) = N3.frac (18981954526965915468560057483195877296593653319808864303800257217693010437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18981954526965915468560057483195877296593653319808864303800257217693010437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18981954526965915468560057483195877296593653319808864303800257217693010437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH3)) = q11EdgeS002G033082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P02AtanDown ^ 2) 2 3 q11EdgeS002G033082P02AtanH3 q11EdgeS002G033082P02AtanH2 q11EdgeS002G033082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e09f9b24853b1489 : q11EdgeS002G033082P02AtanH1 = N3.frac (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanH1_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 1 5 = q11EdgeS002G033082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH1 = N3.frac (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e09f9b24853b1489
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P02AtanH2 = N3.frac (18981954526965915468560057483195877296593653319808864303800257217693010437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eeaf8bcd76386eba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3338962265278766309569 : Int) * (18981954526965915468560057483195877296593653319808864303800257217693010437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-63380029886776646102590687172442004567925438419260540113445057373594348370083396176488289971653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH2) = N3.frac (-63380029886776646102590687172442004567925438419260540113445057373594348370083396176488289971653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-63380029886776646102590687172442004567925438419260540113445057373594348370083396176488289971653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH2)) = N3.frac (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH2)) = q11EdgeS002G033082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P02AtanDown ^ 2) 1 4 q11EdgeS002G033082P02AtanH2 q11EdgeS002G033082P02AtanH1 q11EdgeS002G033082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a9268f8b38a2d20 : q11EdgeS002G033082P02AtanH0 = N3.frac (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanH0_exact : hsum (-q11EdgeS002G033082P02AtanDown ^ 2) 0 6 = q11EdgeS002G033082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge8 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (-3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P02AtanH0 = N3.frac (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a9268f8b38a2d20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P02AtanH1 = N3.frac (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e09f9b24853b1489
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3338962265278766309569 : Int) * (9573592729834516889703073651209716949987245355807043949296059071668061055054290960372422688199227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-31965864868064586703836306693321542555282239560957229297354578518910840011346694508297386928488056849798219877028503163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH1) = N3.frac (-31965864868064586703836306693321542555282239560957229297354578518910840011346694508297386928488056849798219877028503163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-31965864868064586703836306693321542555282239560957229297354578518910840011346694508297386928488056849798219877028503163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH1)) = N3.frac (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P02AtanDown ^ 2)) * q11EdgeS002G033082P02AtanH1)) = q11EdgeS002G033082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P02AtanDown ^ 2) 0 5 q11EdgeS002G033082P02AtanH1 q11EdgeS002G033082P02AtanH0 q11EdgeS002G033082P02AtanH1_exact hBridge33
theorem q11EdgeS002G033082P02AtanP0_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0cb41a4871b0f6e : q11EdgeS002G033082P02AtanP1 = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanP1_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP1 = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0cb41a4871b0f6e
  have hBridge2 : q11EdgeS002G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge10 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3338962265278766309569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02AtanP0 * (q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3338962265278766309569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3338962265278766309569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P02AtanP0 * (q11EdgeS002G033082P02AtanDown ^ 2)) = q11EdgeS002G033082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02AtanDown ^ 2) 0 q11EdgeS002G033082P02AtanP0 q11EdgeS002G033082P02AtanP1 q11EdgeS002G033082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ece1e9d34e4e1828 : q11EdgeS002G033082P02AtanP2 = N3.frac (11148669008955510601886109482920719540965761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanP2_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP2 = N3.frac (11148669008955510601886109482920719540965761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ece1e9d34e4e1828
  have hBridge2 : q11EdgeS002G033082P02AtanP1 = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0cb41a4871b0f6e
  have hBridge3 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge10 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3338962265278766309569 : Int) * (3338962265278766309569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11148669008955510601886109482920719540965761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02AtanP1 * (q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (11148669008955510601886109482920719540965761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11148669008955510601886109482920719540965761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11148669008955510601886109482920719540965761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P02AtanP1 * (q11EdgeS002G033082P02AtanDown ^ 2)) = q11EdgeS002G033082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02AtanDown ^ 2) 1 q11EdgeS002G033082P02AtanP1 q11EdgeS002G033082P02AtanP2 q11EdgeS002G033082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0241ee428b912a0a : q11EdgeS002G033082P02AtanP3 = N3.frac (37224985128985270279737965692924789245329701457849753908155667009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanP3_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP3 = N3.frac (37224985128985270279737965692924789245329701457849753908155667009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0241ee428b912a0a
  have hBridge2 : q11EdgeS002G033082P02AtanP2 = N3.frac (11148669008955510601886109482920719540965761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ece1e9d34e4e1828
  have hBridge3 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge10 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11148669008955510601886109482920719540965761 : Int) * (3338962265278766309569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (37224985128985270279737965692924789245329701457849753908155667009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02AtanP2 * (q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (37224985128985270279737965692924789245329701457849753908155667009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37224985128985270279737965692924789245329701457849753908155667009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (37224985128985270279737965692924789245329701457849753908155667009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P02AtanP2 * (q11EdgeS002G033082P02AtanDown ^ 2)) = q11EdgeS002G033082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02AtanDown ^ 2) 2 q11EdgeS002G033082P02AtanP2 q11EdgeS002G033082P02AtanP3 q11EdgeS002G033082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_025fc18208b1ddbe : q11EdgeS002G033082P02AtanP4 = N3.frac (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanP4_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP4 = N3.frac (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_025fc18208b1ddbe
  have hBridge2 : q11EdgeS002G033082P02AtanP3 = N3.frac (37224985128985270279737965692924789245329701457849753908155667009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0241ee428b912a0a
  have hBridge3 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge10 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37224985128985270279737965692924789245329701457849753908155667009 : Int) * (3338962265278766309569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02AtanP3 * (q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P02AtanP3 * (q11EdgeS002G033082P02AtanDown ^ 2)) = q11EdgeS002G033082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02AtanDown ^ 2) 3 q11EdgeS002G033082P02AtanP3 q11EdgeS002G033082P02AtanP4 q11EdgeS002G033082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f8ea1089d0f9583 : q11EdgeS002G033082P02AtanP5 = N3.frac (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanP5_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP5 = N3.frac (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f8ea1089d0f9583
  have hBridge2 : q11EdgeS002G033082P02AtanP4 = N3.frac (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_025fc18208b1ddbe
  have hBridge3 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge10 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124292820671245046933039190786183017745789874043273477782937342992007805648272574309121 : Int) * (3338962265278766309569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02AtanP4 * (q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P02AtanP4 * (q11EdgeS002G033082P02AtanDown ^ 2)) = q11EdgeS002G033082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02AtanDown ^ 2) 4 q11EdgeS002G033082P02AtanP4 q11EdgeS002G033082P02AtanP5 q11EdgeS002G033082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b45a662b37ec9c7a : q11EdgeS002G033082P02AtanP6 = N3.frac (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanP6_exact : (q11EdgeS002G033082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P02AtanP6 = N3.frac (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b45a662b37ec9c7a
  have hBridge2 : q11EdgeS002G033082P02AtanP5 = N3.frac (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f8ea1089d0f9583
  have hBridge3 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57783754337 : Int) * (57783754337 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3338962265278766309569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P02AtanDown ^ 2) = (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanDown) := pow_two q11EdgeS002G033082P02AtanDown
  have hBridge10 : (q11EdgeS002G033082P02AtanDown ^ 2) = N3.frac (3338962265278766309569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415009038066347833202016338931194316709728099662406599966516341119441814787676368694774203499013980986278849 : Int) * (3338962265278766309569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P02AtanP5 * (q11EdgeS002G033082P02AtanDown ^ 2)) = N3.frac (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P02AtanP5 * (q11EdgeS002G033082P02AtanDown ^ 2)) = q11EdgeS002G033082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P02AtanDown ^ 2) 5 q11EdgeS002G033082P02AtanP5 q11EdgeS002G033082P02AtanP6 q11EdgeS002G033082P02AtanP5_exact hBridge19
def q11EdgeS002G033082P02AtanSeries : QI := ⟨((1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Rat) / (45045 * 2 ^ 507)), ((1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G033082P02AtanShifted : QI := ⟨((1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Rat) / (45045 * 2 ^ 507)), ((1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G033082P02AtanPositive : QI := ⟨((527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971 : Rat) / (859165191650390625 * 2 ^ 507)), ((527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G033082P02AtanValue : QI := ⟨((805982051783 : Rat) / 549755813888), ((100747756473 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e2193fa711c358af : q11EdgeS002G033082P02AtanSeries.lo = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bf96b7cb4213f33 : q11EdgeS002G033082P02AtanSeries.hi = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanSeries_exact : atser q11EdgeS002G033082P02AtanRatio = q11EdgeS002G033082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P02AtanRatio q11EdgeS002G033082P02AtanDown q11EdgeS002G033082P02AtanUp q11EdgeS002G033082P02AtanH0 q11EdgeS002G033082P02AtanP6 q11EdgeS002G033082P02AtanSeries
    q11EdgeS002G033082P02AtanDown_exact q11EdgeS002G033082P02AtanUp_exact q11EdgeS002G033082P02AtanH0_exact q11EdgeS002G033082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02AtanDown = N3.frac (57783754337) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082P02AtanUp = N3.frac (115567508675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P02AtanH0 = N3.frac (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a9268f8b38a2d20
  have hBridge7 : q11EdgeS002G033082P02AtanP6 = N3.frac (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b45a662b37ec9c7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (57783754337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57783754337 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57783754337 : Int) * (8705823029244375123411163625914526254859200741057460223786858966806620420035874730678930297754790835655479603253411012997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (503055139223254138870264736403155152070520708145432631172448902386819391736560738164457345547409096312335173762309327932308962117989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanH0) = N3.frac (503055139223254138870264736403155152070520708145432631172448902386819391736560738164457345547409096312335173762309327932308962117989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57783754337 : Int) * (1385699517853174519405583102836333918129730424665732369319456849141498716822169903049662920780391853305774093988513074561691006081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) = N3.frac (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) / (13 : Rat)) = N3.frac (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((503055139223254138870264736403155152070520708145432631172448902386819391736560738164457345547409096312335173762309327932308962117989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanH0) - ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) / (13 : Rat))) = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((503055139223254138870264736403155152070520708145432631172448902386819391736560738164457345547409096312335173762309327932308962117989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (80070920524527182064920253280532927042909013354919364570944450445064431204852994993096829325032055178016991590650988000385317046686877123297 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1976508126114955116616549479722222856300472294325374134781169059235360909483124895594388862739047285477486693992718539120993057824877167211272540571318974313 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanH0) + ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) / (13 : Rat))) = N3.frac (1976508126114955116616549479722222856300472294325374134781169059235360909483124895594388862739047285477486693992718539120993057824877167211272540571318974313) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((115567508675 : Int) * 549755813888 - (57783754337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G033082P02AtanUp - q11EdgeS002G033082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1976508126114955116616549479722222856300472294325374134781169059235360909483124895594388862739047285477486693992718539120993057824877167211272540571318974313 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanH0) + ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P02AtanUp - q11EdgeS002G033082P02AtanDown)) = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082P02AtanSeries.lo = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2193fa711c358af
  have hBridge52 : q11EdgeS002G033082P02AtanSeries.hi = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bf96b7cb4213f33
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanH0) - ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) / (13 : Rat))) = q11EdgeS002G033082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanH0) + ((q11EdgeS002G033082P02AtanDown * q11EdgeS002G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P02AtanUp - q11EdgeS002G033082P02AtanDown)) = q11EdgeS002G033082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7c5911a2144368c : q11EdgeS002G033082P02AtanShifted.lo = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f34a37394bf37ee : q11EdgeS002G033082P02AtanShifted.hi = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanShifted_exact : atanS q11EdgeS002G033082P02AtanReduced = q11EdgeS002G033082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P02AtanReduced q11EdgeS002G033082P02AtanRatio q11EdgeS002G033082P02AtanIndex q11EdgeS002G033082P02AtanSeries q11EdgeS002G033082P02AtanShifted
    q11EdgeS002G033082P02AtanIndex_exact q11EdgeS002G033082P02AtanRatio_exact q11EdgeS002G033082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02AtanSeries.lo = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2193fa711c358af
  have hBridge5 : q11EdgeS002G033082P02AtanSeries.hi = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bf96b7cb4213f33
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082P02AtanSeries.lo) = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082P02AtanSeries.hi) = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082P02AtanShifted.lo = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7c5911a2144368c
  have hBridge17 : q11EdgeS002G033082P02AtanShifted.hi = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f34a37394bf37ee
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082P02AtanSeries.lo) = q11EdgeS002G033082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082P02AtanSeries.hi) = q11EdgeS002G033082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c5d6c0d80f8f7b2e : q11EdgeS002G033082P02AtanPositive.lo = N3.frac (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8b7a6f81a745e05 : q11EdgeS002G033082P02AtanPositive.hi = N3.frac (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P02AtanPositive_exact : atanP q11EdgeS002G033082P02AtanMagnitude = q11EdgeS002G033082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P02AtanMagnitude q11EdgeS002G033082P02AtanReduced q11EdgeS002G033082P02AtanShifted q11EdgeS002G033082P02AtanPositive
    q11EdgeS002G033082P02AtanReduced_exact q11EdgeS002G033082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02AtanMagnitude = N3.frac (36267234616589401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (36267234616589401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32455256784558150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P02AtanShifted.lo = N3.frac (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7c5911a2144368c
  have hBridge24 : q11EdgeS002G033082P02AtanShifted.hi = N3.frac (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f34a37394bf37ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1976508126132120541842255518548221885501648219159657045344687568206363195279795411948775623280834295781746337039702719310490587283901270490627220846175156073 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P02AtanShifted.hi) = N3.frac (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1976508126114400225137314506350512958945238201140966775318619468038884264441540599086139231483745124450264221850334881369269846478034496964139000512854526103 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P02AtanShifted.lo) = N3.frac (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P02AtanPositive.lo = N3.frac (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5d6c0d80f8f7b2e
  have hBridge46 : q11EdgeS002G033082P02AtanPositive.hi = N3.frac (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8b7a6f81a745e05
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P02AtanShifted.hi) = q11EdgeS002G033082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P02AtanShifted.lo) = q11EdgeS002G033082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P02AtanValue_exact : atanI q11EdgeS002G033082P02AtanArgument = q11EdgeS002G033082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P02AtanArgument q11EdgeS002G033082P02AtanMagnitude q11EdgeS002G033082P02AtanPositive q11EdgeS002G033082P02AtanValue
    q11EdgeS002G033082P02AtanMagnitude_exact q11EdgeS002G033082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02AtanArgument = N3.frac (36267234616589401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (36267234616589401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36267234616589401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P02AtanPositive.lo = N3.frac (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5d6c0d80f8f7b2e
  have hBridge10 : q11EdgeS002G033082P02AtanPositive.hi = N3.frac (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8b7a6f81a745e05
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1611964103566 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270059342425293627529497481045380992183697040181456476153603044990797741866959576045633637254717218032150834517371500365616196466834658127864214756486225742201263275114496 rfl
  have hInt13 : (527764306760736761637175451757802737033234134343589953398736454199496970407040075366787719531536512644218444828749642210666710062113872749909698625306167076695646233694971 : Int) * 1099511627776 < ((1611964103566 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89925716004105079830717679827663938996963704359583205101950811639793925269389460391663485081269971320538840010279728634896965938217606349887698146988974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P02AtanPositive.lo) = N3.frac (1611964103566) 1099511627776 := root129_rdn_cert (1611964103566 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1611964103568 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281696262158938244137512241141322099647936355117675442730050165876794729497328756164171481234642310702601971476084660608581426009806459811214871492904767210190240871350271 rfl
  have hInt17 : (527764306761074749857377114495737330640157166363216451820700932318096771223410290268811153479803119034967440266886942009763622881885513094559943200402882065199212927118597 : Int) * 1099511627776 ≤ (1611964103568 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78288796270460463222702919731722831532724389423364238525503690753796937639020280273125641101344878650087703051566568391931736395245804666537041410570432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G033082P02AtanPositive.hi) = N3.frac (1611964103568) 1099511627776 := root129_rup_cert (1611964103568 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P02AtanValue.lo = N3.frac (805982051783) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G033082P02AtanValue.hi = N3.frac (100747756473) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611964103566 : Int) * 549755813888 = (805982051783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P02AtanPositive.lo) = q11EdgeS002G033082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611964103568 : Int) * 68719476736 = (100747756473 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P02AtanPositive.hi) = q11EdgeS002G033082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P02 : EV := ⟨⟨((-426140580569 : Rat) / 1099511627776), ((-213070290283 : Rat) / 549755813888)⟩, ⟨((352130230559 : Rat) / 549755813888), ((704260461119 : Rat) / 1099511627776)⟩, ⟨((805982051783 : Rat) / 549755813888), ((100747756473 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G033082P02AtU_exact : edge q11EdgeS002G033082P02U q11EdgeS002G033082Y = q11EdgeS002G033082P02 := by
  refine q11Edge082_exact q11EdgeS002G033082P02U q11EdgeS002G033082Y q11EdgeS002G033082P02LogArgument q11EdgeS002G033082P02AtanArgument q11EdgeS002G033082P02LogValue q11EdgeS002G033082P02AtanValue q11EdgeS002G033082P02
    q11EdgeS002G033082P02LogArgument_exact q11EdgeS002G033082P02AtanArgument_exact q11EdgeS002G033082P02LogValue_exact q11EdgeS002G033082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P02U = N3.frac (36267234616589401) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (36267234616589401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36267234616589401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P02LogValue.lo = N3.frac (352130230559) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G033082P02LogValue.hi = N3.frac (704260461119) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (352130230559 : Int) * (549755813888 : Int) = (352130230559 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) = N3.frac (352130230559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (704260461119 : Int) * (1099511627776 : Int) = (704260461119 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) = N3.frac (704260461119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P02AtanValue.lo = N3.frac (805982051783) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G033082P02AtanValue.hi = N3.frac (100747756473) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((352130230559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197625583329 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) - (1 : Rat)) = N3.frac (-197625583329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36267234616589401 : Int) * (-197625583329 : Int) * (10565627394478385460674560000 : Int) = (-7167333396833182033103695929 : Int) * 19218764272370000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7167333396833182033103695929) (10565627394478385460674560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (805982051783 : Int) * (8452501915582708368539648 : Int) = (2457908571529487210859375 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.lo) = N3.frac (2457908571529487210859375) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7167333396833182033103695929 : Int) * 8452501915582708368539648 + (2457908571529487210859375 : Int) * 10565627394478385460674560000) * (10565627394478385460674560000 : Int) = (-4094947682421323019529477179 : Int) * 10565627394478385460674560000 * 8452501915582708368539648 := rfl
  have hBridge57 : ((q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.lo)) = N3.frac (-4094947682421323019529477179) (10565627394478385460674560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((704260461119 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-395251166657 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) - (1 : Rat)) = N3.frac (-395251166657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36267234616589401 : Int) * (-395251166657 : Int) * (21131254788956770921349120000 : Int) = (-14334666793630096831590802457 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) - (1 : Rat))) = N3.frac (-14334666793630096831590802457) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (81274056880602965082112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (100747756473 : Int) * (81274056880602965082112 : Int) = (23633736264735930703125 : Int) * 15375011417896 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.hi) = N3.frac (23633736264735930703125) (81274056880602965082112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (81274056880602965082112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14334666793630096831590802457 : Int) * 81274056880602965082112 + (23633736264735930703125 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (-8189895364798754848778302457 : Int) * 21131254788956770921349120000 * 81274056880602965082112 := rfl
  have hBridge77 : ((q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.hi)) = N3.frac (-8189895364798754848778302457) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10565627394478385460674560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-426140580569 : Int) * 10565627394478385460674560000 ≤ (-4094947682421323019529477179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2122390879270626072090116096 rfl
  have hInt80 : (-4094947682421323019529477179 : Int) * 1099511627776 < ((-426140580569 : Int)+1) * 10565627394478385460674560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8443236515207759388584443903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.lo))) = N3.frac (-426140580569) 1099511627776 := root129_rdn_cert (-426140580569 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-426140580566 : Int)-1) * 21131254788956770921349120000 < (-8189895364798754848778302457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10241146251133432248420794367 rfl
  have hInt84 : (-8189895364798754848778302457 : Int) * 1099511627776 ≤ (-426140580566 : Int) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10890108537823338672928325632 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.hi))) = N3.frac (-426140580566) 1099511627776 := root129_rup_cert (-426140580566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P02.g.lo = N3.frac (-426140580569) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-426140580569 : Int) * 1099511627776 = (-426140580569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.lo))) = q11EdgeS002G033082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P02.g.hi = N3.frac (-213070290283) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-426140580566 : Int) * 549755813888 = (-213070290283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P02AtanValue.hi))) = q11EdgeS002G033082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P02.l.lo = N3.frac (352130230559) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (352130230559 : Int) * 549755813888 = (352130230559 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.lo) = q11EdgeS002G033082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P02.l.hi = N3.frac (704260461119) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (704260461119 : Int) * 1099511627776 = (704260461119 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P02LogValue.hi) = q11EdgeS002G033082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P02.a.lo = N3.frac (805982051783) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (805982051783 : Int) * 549755813888 = (805982051783 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G033082P02AtanValue.lo = q11EdgeS002G033082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P02.a.hi = N3.frac (100747756473) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (100747756473 : Int) * 68719476736 = (100747756473 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G033082P02AtanValue.hi = q11EdgeS002G033082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P02_exact : edge (q11EdgeS002G033082X - pinnedEdge 2) q11EdgeS002G033082Y = q11EdgeS002G033082P02 := by
  rw [q11EdgeS002G033082P02U_exact]
  exact q11EdgeS002G033082P02AtU_exact

end Li2Lean.P0.Q11Data
end
