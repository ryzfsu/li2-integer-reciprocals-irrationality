/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P01U : Rat := ((5076117925169320186783 : Rat) / 2504535557560319522500)
def q11EdgeS001G015082P01LogArgument : Rat := ((25826435483730463115271363096202230007889089 : Rat) / 6272698359083980584078981032294628006250000)
def q11EdgeS001G015082P01AtanArgument : Rat := ((5076117925169320186783 : Rat) / 243848915325000000000)
theorem q11EdgeS001G015082P01U_exact : q11EdgeS001G015082X - pinnedEdge 1 = q11EdgeS001G015082P01U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (12 : Int) * 5009071115120639045000) * (2504535557560319522500 : Int) = (5076117925169320186783 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 1) = N3.frac (5076117925169320186783) (2504535557560319522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P01U = N3.frac (5076117925169320186783) (2504535557560319522500) := rfl
  have hInt9 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076117925169320186783 : Int) * 2504535557560319522500 = (5076117925169320186783 : Int) * 2504535557560319522500 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 1) = q11EdgeS001G015082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P01LogArgument_exact : q11EdgeS001G015082P01U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P01LogArgument := by
  have hBridge1 : q11EdgeS001G015082P01U = N3.frac (5076117925169320186783) (2504535557560319522500) := rfl
  have hInt2 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076117925169320186783 : Int) * (5076117925169320186783 : Int) * (6272698359083980584078981032294628006250000 : Int) = (25766973190225284095415738096202230007889089 : Int) * 2504535557560319522500 * 2504535557560319522500 := rfl
  have hBridge6 : (q11EdgeS001G015082P01U * q11EdgeS001G015082P01U) = N3.frac (25766973190225284095415738096202230007889089) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01U ^ 2) = (q11EdgeS001G015082P01U * q11EdgeS001G015082P01U) := pow_two q11EdgeS001G015082P01U
  have hBridge8 : (q11EdgeS001G015082P01U ^ 2) = N3.frac (25766973190225284095415738096202230007889089) (6272698359083980584078981032294628006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25766973190225284095415738096202230007889089 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 6272698359083980584078981032294628006250000) * (6272698359083980584078981032294628006250000 : Int) = (25826435483730463115271363096202230007889089 : Int) * 6272698359083980584078981032294628006250000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P01U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (25826435483730463115271363096202230007889089) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P01LogArgument = N3.frac (25826435483730463115271363096202230007889089) (6272698359083980584078981032294628006250000) := rfl
  have hInt23 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25826435483730463115271363096202230007889089 : Int) * 6272698359083980584078981032294628006250000 = (25826435483730463115271363096202230007889089 : Int) * 6272698359083980584078981032294628006250000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P01U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P01AtanArgument_exact : q11EdgeS001G015082P01U / q11EdgeS001G015082Y = q11EdgeS001G015082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P01U = N3.frac (5076117925169320186783) (2504535557560319522500) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076117925169320186783 : Int) * 1001814223024127809 * (243848915325000000000 : Int) = (5076117925169320186783 : Int) * 2504535557560319522500 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P01U / q11EdgeS001G015082Y) = N3.frac (5076117925169320186783) (243848915325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P01AtanArgument = N3.frac (5076117925169320186783) (243848915325000000000) := rfl
  have hInt10 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076117925169320186783 : Int) * 243848915325000000000 = (5076117925169320186783 : Int) * 243848915325000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P01U / q11EdgeS001G015082Y) = q11EdgeS001G015082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P01LogK : Int := 2
def q11EdgeS001G015082P01LogDown : Rat := ((1131748431567 : Rat) / 1099511627776)
def q11EdgeS001G015082P01LogUp : Rat := ((70734276973 : Rat) / 68719476736)
def q11EdgeS001G015082P01LogY : Rat := ((32236803791 : Rat) / 2231260059343)
theorem q11EdgeS001G015082P01LogK_exact : logRed q11EdgeS001G015082P01LogArgument = q11EdgeS001G015082P01LogK := by
  have hBridge1 : q11EdgeS001G015082P01LogArgument = N3.frac (25826435483730463115271363096202230007889089) (6272698359083980584078981032294628006250000) := rfl
  have hInt2 : (6272698359083980584078981032294628006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (601214563937355863692946305626682808393809 : Int) * 25826435483730463115271363096202230007889089 + (-2475366781334396695559587165791996463963953 : Int) * 6272698359083980584078981032294628006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P01LogArgument.num = (25826435483730463115271363096202230007889089 : Int) ∧ q11EdgeS001G015082P01LogArgument.den = (6272698359083980584078981032294628006250000 : Nat) := N3.canonical hInt2 (601214563937355863692946305626682808393809) (-2475366781334396695559587165791996463963953) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25826435483730463115271363096202230007889089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25826435483730463115271363096202230007889089 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25826435483730463115271363096202230007889089 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6272698359083980584078981032294628006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6272698359083980584078981032294628006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6272698359083980584078981032294628006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25826435483730463115271363096202230007889089 : Int) * 1 * (25090793436335922336315924129178512025000000 : Int) = (25826435483730463115271363096202230007889089 : Int) * 6272698359083980584078981032294628006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P01LogArgument / pow2z (2 : Int)) = N3.frac (25826435483730463115271363096202230007889089) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25826435483730463115271363096202230007889089 : Int) * 3 ≤ (4 : Int) * 25090793436335922336315924129178512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22883867294152299999449607228107358076332733 rfl
  have hBridge42 : (q11EdgeS001G015082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt45 : (2 : Int) * 25090793436335922336315924129178512025000000 ≤ (25826435483730463115271363096202230007889089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27297719578519544673182241030249665973667267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25826435483730463115271363096202230007889089 : Int) - (Nat.log2 6272698359083980584078981032294628006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G015082P01LogDown_exact : rdn (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK) = q11EdgeS001G015082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogArgument = N3.frac (25826435483730463115271363096202230007889089) (6272698359083980584078981032294628006250000) := rfl
  have hInt10 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25826435483730463115271363096202230007889089 : Int) * 1 * (25090793436335922336315924129178512025000000 : Int) = (25826435483730463115271363096202230007889089 : Int) * 6272698359083980584078981032294628006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK) = N3.frac (25826435483730463115271363096202230007889089) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25090793436335922336315924129178512025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131748431567 : Int) * 25090793436335922336315924129178512025000000 ≤ (25826435483730463115271363096202230007889089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23569093244474943659697915202686474884736064 rfl
  have hInt18 : (25826435483730463115271363096202230007889089 : Int) * 1099511627776 < ((1131748431567 : Int)+1) * 25090793436335922336315924129178512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521700191860978676618008926492037140263935 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK)) = N3.frac (1131748431567) 1099511627776 := root129_rdn_cert (1131748431567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P01LogDown = N3.frac (1131748431567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131748431567 : Int) * 1099511627776 = (1131748431567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK)) = q11EdgeS001G015082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P01LogUp_exact : rup (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK) = q11EdgeS001G015082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogArgument = N3.frac (25826435483730463115271363096202230007889089) (6272698359083980584078981032294628006250000) := rfl
  have hInt10 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25826435483730463115271363096202230007889089 : Int) * 1 * (25090793436335922336315924129178512025000000 : Int) = (25826435483730463115271363096202230007889089 : Int) * 6272698359083980584078981032294628006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK) = N3.frac (25826435483730463115271363096202230007889089) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25090793436335922336315924129178512025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131748431568 : Int)-1) * 25090793436335922336315924129178512025000000 < (25826435483730463115271363096202230007889089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23569093244474943659697915202686474884736063 rfl
  have hInt18 : (25826435483730463115271363096202230007889089 : Int) * 1099511627776 ≤ (1131748431568 : Int) * 25090793436335922336315924129178512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1521700191860978676618008926492037140263936 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK)) = N3.frac (1131748431568) 1099511627776 := root129_rup_cert (1131748431568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P01LogUp = N3.frac (70734276973) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131748431568 : Int) * 68719476736 = (70734276973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P01LogArgument / pow2z q11EdgeS001G015082P01LogK)) = q11EdgeS001G015082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P01LogY_exact : logCoordinate q11EdgeS001G015082P01LogDown = q11EdgeS001G015082P01LogY := by
  have hBridge1 : q11EdgeS001G015082P01LogDown = N3.frac (1131748431567) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131748431567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32236803791 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P01LogDown - (1 : Rat)) = N3.frac (32236803791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131748431567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231260059343 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P01LogDown + (1 : Rat)) = N3.frac (2231260059343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32236803791 : Int) * 1099511627776 * (2231260059343 : Int) = (32236803791 : Int) * 1099511627776 * (2231260059343 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P01LogDown - (1 : Rat)) / (q11EdgeS001G015082P01LogDown + (1 : Rat))) = N3.frac (32236803791) (2231260059343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P01LogDown = ((q11EdgeS001G015082P01LogDown - (1 : Rat)) / (q11EdgeS001G015082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P01LogDown = N3.frac (32236803791) (2231260059343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt23 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32236803791 : Int) * 2231260059343 = (32236803791 : Int) * 2231260059343 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P01LogDown = q11EdgeS001G015082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P01LogH0 : Rat := ((1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156 : Rat) / 1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255)
def q11EdgeS001G015082P01LogH1 : Rat := ((101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621 : Rat) / 304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495)
def q11EdgeS001G015082P01LogH2 : Rat := ((12218027598555732940594679448238660567654633130806744998344837778031530383776 : Rat) / 61081029376728910624590346823712960100003901632366640474456485202919302562255)
def q11EdgeS001G015082P01LogH3 : Rat := ((350597193591697793986554106738507117817567712615065 : Rat) / 2453781909367745947190704360565494764423877067380899)
def q11EdgeS001G015082P01LogH4 : Rat := ((54773088880280541585253268 : Rat) / 492873623789513460277573251)
def q11EdgeS001G015082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P01LogP1 : Rat := ((1039211518659431971681 : Rat) / 4978521452419327881591649)
def q11EdgeS001G015082P01LogP2 : Rat := ((1079960580514442925051540568791091185965761 : Rat) / 24785675852199454012027316773388836004281586539201)
def q11EdgeS001G015082P01LogP3 : Rat := ((1122307474968735988013568150096051602068368260184060412387614241 : Rat) / 123396018942886688130485549138814060808088690166397253483750475157412732449)
def q11EdgeS001G015082P01LogP4 : Rat := ((1166314855465092559695768088265898458989703976933959280136613165497210253766264309121 : Rat) / 614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401)
def q11EdgeS001G015082P01LogP5 : Rat := ((1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401 : Rat) / 3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249)
def q11EdgeS001G015082P01LogP6 : Rat := ((1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081 : Rat) / 15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601)
theorem q11EdgeS001G015082P01LogH6_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 6 0 = q11EdgeS001G015082P01LogH6 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P01LogH5_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 5 1 = q11EdgeS001G015082P01LogH5 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1039211518659431971681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4978521452419327881591649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH6)) = q11EdgeS001G015082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 5 0 q11EdgeS001G015082P01LogH6 q11EdgeS001G015082P01LogH5 q11EdgeS001G015082P01LogH6_exact hBridge32
theorem q11EdgeS001G015082P01LogH4_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 4 2 = q11EdgeS001G015082P01LogH4 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH4 = N3.frac (54773088880280541585253268) (492873623789513460277573251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54763735976612606697508139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1039211518659431971681 : Int) * (1 : Int) * (54763735976612606697508139 : Int) = (1039211518659431971681 : Int) * 4978521452419327881591649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH5) = N3.frac (1039211518659431971681) (54763735976612606697508139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54763735976612606697508139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492873623789513460277573251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54763735976612606697508139 + (1039211518659431971681 : Int) * 9) * (492873623789513460277573251 : Int) = (54773088880280541585253268 : Int) * 9 * 54763735976612606697508139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH5)) = N3.frac (54773088880280541585253268) (492873623789513460277573251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492873623789513460277573251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492873623789513460277573251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54773088880280541585253268 : Int) * 492873623789513460277573251 = (54773088880280541585253268 : Int) * 492873623789513460277573251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH5)) = q11EdgeS001G015082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 4 1 q11EdgeS001G015082P01LogH5 q11EdgeS001G015082P01LogH4 q11EdgeS001G015082P01LogH5_exact hBridge32
theorem q11EdgeS001G015082P01LogH3_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 3 3 = q11EdgeS001G015082P01LogH3 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH3 = N3.frac (350597193591697793986554106738507117817567712615065) (2453781909367745947190704360565494764423877067380899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P01LogH4 = N3.frac (54773088880280541585253268) (492873623789513460277573251) := rfl
  have hInt19 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492873623789513460277573251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2453781909367745947190704360565494764423877067380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1039211518659431971681 : Int) * (54773088880280541585253268 : Int) * (2453781909367745947190704360565494764423877067380899 : Int) = (56920824876944387882055229150722899870988703508 : Int) * 4978521452419327881591649 * 492873623789513460277573251 := rfl
  have hBridge23 : ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH4) = N3.frac (56920824876944387882055229150722899870988703508) (2453781909367745947190704360565494764423877067380899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2453781909367745947190704360565494764423877067380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2453781909367745947190704360565494764423877067380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2453781909367745947190704360565494764423877067380899 + (56920824876944387882055229150722899870988703508 : Int) * 7) * (2453781909367745947190704360565494764423877067380899 : Int) = (350597193591697793986554106738507117817567712615065 : Int) * 7 * 2453781909367745947190704360565494764423877067380899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH4)) = N3.frac (350597193591697793986554106738507117817567712615065) (2453781909367745947190704360565494764423877067380899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2453781909367745947190704360565494764423877067380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2453781909367745947190704360565494764423877067380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350597193591697793986554106738507117817567712615065 : Int) * 2453781909367745947190704360565494764423877067380899 = (350597193591697793986554106738507117817567712615065 : Int) * 2453781909367745947190704360565494764423877067380899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH4)) = q11EdgeS001G015082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 3 2 q11EdgeS001G015082P01LogH4 q11EdgeS001G015082P01LogH3 q11EdgeS001G015082P01LogH4_exact hBridge32
theorem q11EdgeS001G015082P01LogH2_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 2 4 = q11EdgeS001G015082P01LogH2 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH2 = N3.frac (12218027598555732940594679448238660567654633130806744998344837778031530383776) (61081029376728910624590346823712960100003901632366640474456485202919302562255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P01LogH3 = N3.frac (350597193591697793986554106738507117817567712615065) (2453781909367745947190704360565494764423877067380899) := rfl
  have hInt19 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2453781909367745947190704360565494764423877067380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12216205875345782124918069364742592020000780326473328094891297040583860512451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1039211518659431971681 : Int) * (350597193591697793986554106738507117817567712615065 : Int) * (12216205875345782124918069364742592020000780326473328094891297040583860512451 : Int) = (364344641990163135322016699213709530770560866683380690708147489533974265 : Int) * 4978521452419327881591649 * 2453781909367745947190704360565494764423877067380899 := rfl
  have hBridge23 : ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH3) = N3.frac (364344641990163135322016699213709530770560866683380690708147489533974265) (12216205875345782124918069364742592020000780326473328094891297040583860512451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12216205875345782124918069364742592020000780326473328094891297040583860512451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61081029376728910624590346823712960100003901632366640474456485202919302562255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12216205875345782124918069364742592020000780326473328094891297040583860512451 + (364344641990163135322016699213709530770560866683380690708147489533974265 : Int) * 5) * (61081029376728910624590346823712960100003901632366640474456485202919302562255 : Int) = (12218027598555732940594679448238660567654633130806744998344837778031530383776 : Int) * 5 * 12216205875345782124918069364742592020000780326473328094891297040583860512451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH3)) = N3.frac (12218027598555732940594679448238660567654633130806744998344837778031530383776) (61081029376728910624590346823712960100003901632366640474456485202919302562255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61081029376728910624590346823712960100003901632366640474456485202919302562255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61081029376728910624590346823712960100003901632366640474456485202919302562255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12218027598555732940594679448238660567654633130806744998344837778031530383776 : Int) * 61081029376728910624590346823712960100003901632366640474456485202919302562255 = (12218027598555732940594679448238660567654633130806744998344837778031530383776 : Int) * 61081029376728910624590346823712960100003901632366640474456485202919302562255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH3)) = q11EdgeS001G015082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 2 3 q11EdgeS001G015082P01LogH3 q11EdgeS001G015082P01LogH2 q11EdgeS001G015082P01LogH3_exact hBridge32
theorem q11EdgeS001G015082P01LogH1_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 1 5 = q11EdgeS001G015082P01LogH1 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH1 = N3.frac (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621) (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P01LogH2 = N3.frac (12218027598555732940594679448238660567654633130806744998344837778031530383776) (61081029376728910624590346823712960100003901632366640474456485202919302562255) := rfl
  have hInt19 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61081029376728910624590346823712960100003901632366640474456485202919302562255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1039211518659431971681 : Int) * (12218027598555732940594679448238660567654633130806744998344837778031530383776 : Int) * (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) = (12697115015717955866166481173109930388009302116377771453671444191204215199502406639927266293847456 : Int) * 4978521452419327881591649 * 61081029376728910624590346823712960100003901632366640474456485202919302562255 := rfl
  have hBridge23 : ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH2) = N3.frac (12697115015717955866166481173109930388009302116377771453671444191204215199502406639927266293847456) (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 + (12697115015717955866166481173109930388009302116377771453671444191204215199502406639927266293847456 : Int) * 3) * (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) = (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621 : Int) * 3 * 304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH2)) = N3.frac (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621) (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621 : Int) * 304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 = (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621 : Int) * 304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH2)) = q11EdgeS001G015082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 1 4 q11EdgeS001G015082P01LogH2 q11EdgeS001G015082P01LogH1 q11EdgeS001G015082P01LogH2_exact hBridge32
theorem q11EdgeS001G015082P01LogH0_exact : hsum (q11EdgeS001G015082P01LogY ^ 2) 0 6 = q11EdgeS001G015082P01LogH0 := by
  have hBridge1 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt2 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge6 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge8 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P01LogH0 = N3.frac (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156) (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P01LogH1 = N3.frac (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621) (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495) := rfl
  have hInt19 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1039211518659431971681 : Int) * (101377102144315734551564424856951501269408135895219801246351345572652898837861100461810014657397383621 : Int) * (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) = (105352252276686711924948573072319447533076850726300440018166657352653607306635961198559065370059982569566813071126765236901 : Int) * 4978521452419327881591649 * 304093215087900049787094775127335174017060379779310270424693022385385083867984794165510262173310608495 := rfl
  have hBridge23 : ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH1) = N3.frac (105352252276686711924948573072319447533076850726300440018166657352653607306635961198559065370059982569566813071126765236901) (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 + (105352252276686711924948573072319447533076850726300440018166657352653607306635961198559065370059982569566813071126765236901 : Int) * 1) * (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) = (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156 : Int) * 1 * 1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH1)) = N3.frac (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156) (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156 : Int) * 1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 = (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156 : Int) * 1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P01LogY ^ 2) * q11EdgeS001G015082P01LogH1)) = q11EdgeS001G015082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 0 5 q11EdgeS001G015082P01LogH1 q11EdgeS001G015082P01LogH0 q11EdgeS001G015082P01LogH1_exact hBridge32
theorem q11EdgeS001G015082P01LogP0_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P01LogP0 := by
  have hBridge1 : q11EdgeS001G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P01LogP1_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P01LogP1 := by
  have hBridge1 : q11EdgeS001G015082P01LogP1 = N3.frac (1039211518659431971681) (4978521452419327881591649) := rfl
  have hBridge2 : q11EdgeS001G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt4 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge8 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge10 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1039211518659431971681 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 1 * 4978521452419327881591649 := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogP0 * (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039211518659431971681 : Int) * 4978521452419327881591649 = (1039211518659431971681 : Int) * 4978521452419327881591649 := rfl
  have hBridge19 : (q11EdgeS001G015082P01LogP0 * (q11EdgeS001G015082P01LogY ^ 2)) = q11EdgeS001G015082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 0 q11EdgeS001G015082P01LogP0 q11EdgeS001G015082P01LogP1 q11EdgeS001G015082P01LogP0_exact hBridge19
theorem q11EdgeS001G015082P01LogP2_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P01LogP2 := by
  have hBridge1 : q11EdgeS001G015082P01LogP2 = N3.frac (1079960580514442925051540568791091185965761) (24785675852199454012027316773388836004281586539201) := rfl
  have hBridge2 : q11EdgeS001G015082P01LogP1 = N3.frac (1039211518659431971681) (4978521452419327881591649) := rfl
  have hBridge3 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt4 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge8 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge10 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge9.trans hBridge8
  have hInt11 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24785675852199454012027316773388836004281586539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1039211518659431971681 : Int) * (1039211518659431971681 : Int) * (24785675852199454012027316773388836004281586539201 : Int) = (1079960580514442925051540568791091185965761 : Int) * 4978521452419327881591649 * 4978521452419327881591649 := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogP1 * (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (1079960580514442925051540568791091185965761) (24785675852199454012027316773388836004281586539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24785675852199454012027316773388836004281586539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24785675852199454012027316773388836004281586539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1079960580514442925051540568791091185965761 : Int) * 24785675852199454012027316773388836004281586539201 = (1079960580514442925051540568791091185965761 : Int) * 24785675852199454012027316773388836004281586539201 := rfl
  have hBridge19 : (q11EdgeS001G015082P01LogP1 * (q11EdgeS001G015082P01LogY ^ 2)) = q11EdgeS001G015082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 1 q11EdgeS001G015082P01LogP1 q11EdgeS001G015082P01LogP2 q11EdgeS001G015082P01LogP1_exact hBridge19
theorem q11EdgeS001G015082P01LogP3_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P01LogP3 := by
  have hBridge1 : q11EdgeS001G015082P01LogP3 = N3.frac (1122307474968735988013568150096051602068368260184060412387614241) (123396018942886688130485549138814060808088690166397253483750475157412732449) := rfl
  have hBridge2 : q11EdgeS001G015082P01LogP2 = N3.frac (1079960580514442925051540568791091185965761) (24785675852199454012027316773388836004281586539201) := rfl
  have hBridge3 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt4 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge8 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge10 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge9.trans hBridge8
  have hInt11 : (24785675852199454012027316773388836004281586539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123396018942886688130485549138814060808088690166397253483750475157412732449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1079960580514442925051540568791091185965761 : Int) * (1039211518659431971681 : Int) * (123396018942886688130485549138814060808088690166397253483750475157412732449 : Int) = (1122307474968735988013568150096051602068368260184060412387614241 : Int) * 24785675852199454012027316773388836004281586539201 * 4978521452419327881591649 := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogP2 * (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (1122307474968735988013568150096051602068368260184060412387614241) (123396018942886688130485549138814060808088690166397253483750475157412732449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123396018942886688130485549138814060808088690166397253483750475157412732449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123396018942886688130485549138814060808088690166397253483750475157412732449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1122307474968735988013568150096051602068368260184060412387614241 : Int) * 123396018942886688130485549138814060808088690166397253483750475157412732449 = (1122307474968735988013568150096051602068368260184060412387614241 : Int) * 123396018942886688130485549138814060808088690166397253483750475157412732449 := rfl
  have hBridge19 : (q11EdgeS001G015082P01LogP2 * (q11EdgeS001G015082P01LogY ^ 2)) = q11EdgeS001G015082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 2 q11EdgeS001G015082P01LogP2 q11EdgeS001G015082P01LogP3 q11EdgeS001G015082P01LogP2_exact hBridge19
theorem q11EdgeS001G015082P01LogP4_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P01LogP4 := by
  have hBridge1 : q11EdgeS001G015082P01LogP4 = N3.frac (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121) (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401) := rfl
  have hBridge2 : q11EdgeS001G015082P01LogP3 = N3.frac (1122307474968735988013568150096051602068368260184060412387614241) (123396018942886688130485549138814060808088690166397253483750475157412732449) := rfl
  have hBridge3 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt4 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge8 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge10 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge9.trans hBridge8
  have hInt11 : (123396018942886688130485549138814060808088690166397253483750475157412732449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1122307474968735988013568150096051602068368260184060412387614241 : Int) * (1039211518659431971681 : Int) * (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 : Int) = (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121 : Int) * 123396018942886688130485549138814060808088690166397253483750475157412732449 * 4978521452419327881591649 := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogP3 * (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121) (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121 : Int) * 614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 = (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121 : Int) * 614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 := rfl
  have hBridge19 : (q11EdgeS001G015082P01LogP3 * (q11EdgeS001G015082P01LogY ^ 2)) = q11EdgeS001G015082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 3 q11EdgeS001G015082P01LogP3 q11EdgeS001G015082P01LogP4 q11EdgeS001G015082P01LogP3_exact hBridge19
theorem q11EdgeS001G015082P01LogP5_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P01LogP5 := by
  have hBridge1 : q11EdgeS001G015082P01LogP5 = N3.frac (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401) (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249) := rfl
  have hBridge2 : q11EdgeS001G015082P01LogP4 = N3.frac (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121) (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401) := rfl
  have hBridge3 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt4 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge8 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge10 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge9.trans hBridge8
  have hInt11 : (614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1166314855465092559695768088265898458989703976933959280136613165497210253766264309121 : Int) * (1039211518659431971681 : Int) * (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 : Int) = (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401 : Int) * 614329727450303130883019747731990250539515918746081354393319237142192088622191503364667196309718401 * 4978521452419327881591649 := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogP4 * (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401) (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401 : Int) * 3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 = (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401 : Int) * 3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 := rfl
  have hBridge19 : (q11EdgeS001G015082P01LogP4 * (q11EdgeS001G015082P01LogY ^ 2)) = q11EdgeS001G015082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 4 q11EdgeS001G015082P01LogP4 q11EdgeS001G015082P01LogP5 q11EdgeS001G015082P01LogP4_exact hBridge19
theorem q11EdgeS001G015082P01LogP6_exact : (q11EdgeS001G015082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P01LogP6 := by
  have hBridge1 : q11EdgeS001G015082P01LogP6 = N3.frac (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081) (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601) := rfl
  have hBridge2 : q11EdgeS001G015082P01LogP5 = N3.frac (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401) (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249) := rfl
  have hBridge3 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hInt4 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge8 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge10 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge9.trans hBridge8
  have hInt11 : (3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212047832182934739712131298092105869157452477246696822049044728321395331343012868216953685163440302002401 : Int) * (1039211518659431971681 : Int) * (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 : Int) = (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081 : Int) * 3058453726970252984214388230220428535747252353570133580499370792798239371023090360305974395391969541930605470827486863233249 * 4978521452419327881591649 := rfl
  have hBridge15 : (q11EdgeS001G015082P01LogP5 * (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081) (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081 : Int) * 15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 = (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081 : Int) * 15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 := rfl
  have hBridge19 : (q11EdgeS001G015082P01LogP5 * (q11EdgeS001G015082P01LogY ^ 2)) = q11EdgeS001G015082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01LogY ^ 2) 5 q11EdgeS001G015082P01LogP5 q11EdgeS001G015082P01LogP6 q11EdgeS001G015082P01LogP5_exact hBridge19
def q11EdgeS001G015082P01LogPositive : QI := ⟨((97251252081 : Rat) / 68719476736), ((778010016649 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P01LogPositive_exact : logPos q11EdgeS001G015082P01LogArgument q11EdgeS001G015082P01LogK = q11EdgeS001G015082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P01LogArgument q11EdgeS001G015082P01LogK q11EdgeS001G015082P01LogDown q11EdgeS001G015082P01LogUp q11EdgeS001G015082P01LogY q11EdgeS001G015082P01LogH0 q11EdgeS001G015082P01LogP6 q11EdgeS001G015082P01LogPositive
    q11EdgeS001G015082P01LogDown_exact q11EdgeS001G015082P01LogUp_exact q11EdgeS001G015082P01LogY_exact q11EdgeS001G015082P01LogH0_exact q11EdgeS001G015082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01LogDown = N3.frac (1131748431567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P01LogUp = N3.frac (70734276973) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G015082P01LogY = N3.frac (32236803791) (2231260059343) := rfl
  have hBridge7 : q11EdgeS001G015082P01LogH0 = N3.frac (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156) (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255) := rfl
  have hBridge8 : q11EdgeS001G015082P01LogP6 = N3.frac (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081) (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131748431567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131748431566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231260059343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231260059342 rfl
  have hInt15 : (0 : Int) * 2231260059343 ≤ (32236803791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32236803791 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G015082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32236803791 : Int) * (1514039947102551913898047122532184444642422991867942422787206709092481142263736364312655884784394983238219274872677124065695156 : Int) * (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) = (48807808706480985003722871067142165024560091143674048466276350025973130256523626750898782335896043413295208576304788955399978937991136396 : Int) * 2231260059343 * 1513934594850275227186122173959112125194889915017216122347188542435128488656429728351457325719024923255649708059605997300458255 := rfl
  have hBridge21 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0) = N3.frac (48807808706480985003722871067142165024560091143674048466276350025973130256523626750898782335896043413295208576304788955399978937991136396) (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (48807808706480985003722871067142165024560091143674048466276350025973130256523626750898782335896043413295208576304788955399978937991136396 : Int) * (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) = (97615617412961970007445742134284330049120182287348096932552700051946260513047253501797564671792086826590417152609577910799957875982272792 : Int) * 1 * 3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) = N3.frac (97615617412961970007445742134284330049120182287348096932552700051946260513047253501797564671792086826590417152609577910799957875982272792) (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33974454196055137466327363702212726316428033657849131923070448235522195290768655739499765337126103531234335981183724871012924460729830362357873368176338913856143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32236803791 : Int) * (1259574068370699956299253310994929116359452896732291358233210718177013193842622086277865665905653661825079937941299383826006081 : Int) * (33974454196055137466327363702212726316428033657849131923070448235522195290768655739499765337126103531234335981183724871012924460729830362357873368176338913856143 : Int) = (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * 2231260059343 * 15226577490953250370054868994221487227997775735134913220762839371383441855615690552287873619706721456476773029356768368497718405282094887060457537601 := rfl
  have hBridge31 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) = N3.frac (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071) (33974454196055137466327363702212726316428033657849131923070448235522195290768655739499765337126103531234335981183724871012924460729830362357873368176338913856143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231260059343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32236803791 : Int) * (32236803791 : Int) * (4978521452419327881591649 : Int) = (1039211518659431971681 : Int) * 2231260059343 * 2231260059343 := rfl
  have hBridge36 : (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) = N3.frac (1039211518659431971681) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G015082P01LogY ^ 2) = (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogY) := pow_two q11EdgeS001G015082P01LogY
  have hBridge38 : (q11EdgeS001G015082P01LogY ^ 2) = N3.frac (1039211518659431971681) (4978521452419327881591649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4978521452419327881591649 - (1039211518659431971681 : Int) * 1) * (4978521452419327881591649 : Int) = (4977482240900668449619968 : Int) * 1 * 4978521452419327881591649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2)) = N3.frac (4977482240900668449619968) (4978521452419327881591649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33974454196055137466327363702212726316428033657849131923070448235522195290768655739499765337126103531234335981183724871012924460729830362357873368176338913856143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4978521452419327881591649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33967362402943841260597300472762391194192076552674340388621663393917633218116934595884096078466977155806280958052613833026940027189303319581033855073509993086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4977482240900668449619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * 4978521452419327881591649 * (33967362402943841260597300472762391194192076552674340388621663393917633218116934595884096078466977155806280958052613833026940027189303319581033855073509993086976 : Int) = (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * 33974454196055137466327363702212726316428033657849131923070448235522195290768655739499765337126103531234335981183724871012924460729830362357873368176338913856143 * (4977482240900668449619968 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))) = N3.frac (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071) (33967362402943841260597300472762391194192076552674340388621663393917633218116934595884096078466977155806280958052613833026940027189303319581033855073509993086976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33967362402943841260597300472762391194192076552674340388621663393917633218116934595884096078466977155806280958052613833026940027189303319581033855073509993086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * (16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 : Int) = (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * 1 * 33967362402943841260597300472762391194192076552674340388621663393917633218116934595884096078466977155806280958052613833026940027189303319581033855073509993086976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2)))) = N3.frac (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071) (16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G015082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G015082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G015082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G015082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((70734276973 : Int) * 1099511627776 - (1131748431567 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G015082P01LogUp - q11EdgeS001G015082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131748431567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131748431567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131748431567 : Int) = (1 : Int) * 1099511627776 * (1131748431567 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G015082P01LogUp - q11EdgeS001G015082P01LogDown) / q11EdgeS001G015082P01LogDown) = N3.frac (1) (1131748431567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((97615617412961970007445742134284330049120182287348096932552700051946260513047253501797564671792086826590417152609577910799957875982272792 : Int) * 16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 - (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * 3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465) * (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) = (80980000351262043050243676626701425779383478050043199663370788994654774542796994333689667879367048744476891165939564601909141648325119583529910346029218525295061 : Int) * 3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 * 16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) = N3.frac (80980000351262043050243676626701425779383478050043199663370788994654774542796994333689667879367048744476891165939564601909141648325119583529910346029218525295061) (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G015082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((80980000351262043050243676626701425779383478050043199663370788994654774542796994333689667879367048744476891165939564601909141648325119583529910346029218525295061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520) * (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 : Int) = (378208441225042353503837960032802224387257247757839329178443226610069892571745021873781206629027288830200394516201952377641535446190376513180640664703570978383647688422810621893 : Int) * 2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogK : Rat) * L2.lo)) = N3.frac (378208441225042353503837960032802224387257247757839329178443226610069892571745021873781206629027288830200394516201952377641535446190376513180640664703570978383647688422810621893) (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((97615617412961970007445742134284330049120182287348096932552700051946260513047253501797564671792086826590417152609577910799957875982272792 : Int) * 16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 + (40604642102297873544551303466350632920032691260065461569208906341830571536322857528302628978056115413855768922304124711988156916369853071 : Int) * 3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465) * (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) = (80980000351262043050257076158595184077653179980187095372234399782770596145114833272782471967974035287461231033502323119995714052069479944684866437811620576808491 : Int) * 3377981793947045765611189768774056689717940917221665872015044255643014465327375298019982042144363630407496988365097102917819183852394226465 * 16983681201471920630298650236381195597096038276337170194310831696958816609058467297942048039233488577903140479026306916513470013594651659790516927536754996543488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) = N3.frac (80980000351262043050257076158595184077653179980187095372234399782770596145114833272782471967974035287461231033502323119995714052069479944684866437811620576808491) (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131748431567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((80980000351262043050257076158595184077653179980187095372234399782770596145114833272782471967974035287461231033502323119995714052069479944684866437811620576808491 : Int) * 1131748431567 + (1 : Int) * 2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520) * (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) = (80980000353738129890830682101057535695109713398100878959037991992339694674903319345006216452413770997416189626070989695909797817811795391347256964781884929003051 : Int) * 2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 * 1131748431567 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogUp - q11EdgeS001G015082P01LogDown) / q11EdgeS001G015082P01LogDown)) = N3.frac (80980000353738129890830682101057535695109713398100878959037991992339694674903319345006216452413770997416189626070989695909797817811795391347256964781884929003051) (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G015082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((80980000353738129890830682101057535695109713398100878959037991992339694674903319345006216452413770997416189626070989695909797817811795391347256964781884929003051 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520) * (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 : Int) = (378208441225278491546878390127601441966500410859613876168142484997528330138142583850339220359461326654951311408547235535439224171429687453948576581913091456769464318413114533947 : Int) * 2802307398242866903999277289002897273520846315595633082061287229998204740494647104160437926473525615354018179039340641224722552243117523865435293043564574429675520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogUp - q11EdgeS001G015082P01LogDown) / q11EdgeS001G015082P01LogDown)) + ((q11EdgeS001G015082P01LogK : Rat) * L2.hi)) = N3.frac (378208441225278491546878390127601441966500410859613876168142484997528330138142583850339220359461326654951311408547235535439224171429687453948576581913091456769464318413114533947) (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556020033296 : Int) * 267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 ≤ (378208441225042353503837960032802224387257247757839329178443226610069892571745021873781206629027288830200394516201952377641535446190376513180640664703570978383647688422810621893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225822768106489247908417984561447983768148117608166517504523766010056807033153756240118062063768327217276386159053067387688503481264911308870379855958254326264177006555292499968 rfl
  have hInt114 : (378208441225042353503837960032802224387257247757839329178443226610069892571745021873781206629027288830200394516201952377641535446190376513180640664703570978383647688422810621893 : Int) * 1099511627776 < ((1556020033296 : Int)+1) * 267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41426091131455059800253326721939894031920386305296415278725824863490245397442319214635615921759246878832830439394793446883578298512379404004537464633154825735822993444707500031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogK : Rat) * L2.lo))) = N3.frac (1556020033296) 1099511627776 := root129_rdn_cert (1556020033296 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556020033298 : Int)-1) * 267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 < (378208441225278491546878390127601441966500410859613876168142484997528330138142583850339220359461326654951311408547235535439224171429687453948576581913091456769464318413114533947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218210432951767381911572385722904638119272928503935879015721767311961203805703311232251383766475607172224808626379404131553609329846760394690895369762312965953930445989580111871 rfl
  have hInt118 : (378208441225278491546878390127601441966500410859613876168142484997528330138142583850339220359461326654951311408547235535439224171429687453948576581913091456769464318413114533947 : Int) * 1099511627776 ≤ (1556020033298 : Int) * 267248859237944307708671311283387877800068503913462932783249590873547052430596075454753677985527574096109216598447860834572081779777290712874917320591409152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49038426286176925797098925560483239680795575409527053767527823561585848624892764222502294219051966923884407972068456703018472449930530318184021950829096186046069554010419888128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogUp - q11EdgeS001G015082P01LogDown) / q11EdgeS001G015082P01LogDown)) + ((q11EdgeS001G015082P01LogK : Rat) * L2.hi))) = N3.frac (1556020033298) 1099511627776 := root129_rup_cert (1556020033298 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G015082P01LogPositive.lo = N3.frac (97251252081) (68719476736) := rfl
  have hBridge121 : q11EdgeS001G015082P01LogPositive.hi = N3.frac (778010016649) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556020033296 : Int) * 68719476736 = (97251252081 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogK : Rat) * L2.lo))) = q11EdgeS001G015082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556020033298 : Int) * 549755813888 = (778010016649 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P01LogY * q11EdgeS001G015082P01LogP6) / ((1 : Rat) - (q11EdgeS001G015082P01LogY ^ 2))))) + ((q11EdgeS001G015082P01LogUp - q11EdgeS001G015082P01LogDown) / q11EdgeS001G015082P01LogDown)) + ((q11EdgeS001G015082P01LogK : Rat) * L2.hi))) = q11EdgeS001G015082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G015082P01LogValue : QI := ⟨((97251252081 : Rat) / 68719476736), ((778010016649 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P01LogValue_exact : logI q11EdgeS001G015082P01LogArgument = q11EdgeS001G015082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P01LogArgument q11EdgeS001G015082P01LogK q11EdgeS001G015082P01LogPositive q11EdgeS001G015082P01LogValue q11EdgeS001G015082P01LogK_exact q11EdgeS001G015082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01LogArgument = N3.frac (25826435483730463115271363096202230007889089) (6272698359083980584078981032294628006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6272698359083980584078981032294628006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6272698359083980584078981032294628006249999 rfl
  have hInt7 : (0 : Int) * 6272698359083980584078981032294628006250000 < (25826435483730463115271363096202230007889089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826435483730463115271363096202230007889088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P01LogPositive.lo = N3.frac (97251252081) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G015082P01LogPositive.hi = N3.frac (778010016649) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G015082P01LogValue.lo = N3.frac (97251252081) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G015082P01LogValue.hi = N3.frac (778010016649) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (97251252081 : Int) * 68719476736 = (97251252081 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G015082P01LogPositive.lo = q11EdgeS001G015082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778010016649 : Int) * 549755813888 = (778010016649 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G015082P01LogPositive.hi = q11EdgeS001G015082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P01AtanMagnitude : Rat := ((5076117925169320186783 : Rat) / 243848915325000000000)
def q11EdgeS001G015082P01AtanReduced : Rat := ((243848915325000000000 : Rat) / 5076117925169320186783)
def q11EdgeS001G015082P01AtanRatio : Rat := ((243848915325000000000 : Rat) / 5076117925169320186783)
def q11EdgeS001G015082P01AtanDown : Rat := ((26409425645 : Rat) / 549755813888)
def q11EdgeS001G015082P01AtanUp : Rat := ((52818851291 : Rat) / 1099511627776)
def q11EdgeS001G015082P01AtanIndex : Nat := 0
theorem q11EdgeS001G015082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P01AtanArgument = q11EdgeS001G015082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P01AtanArgument = N3.frac (5076117925169320186783) (243848915325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt5 : (0 : Int) * 243848915325000000000 ≤ (5076117925169320186783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076117925169320186783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P01AtanMagnitude = N3.frac (5076117925169320186783) (243848915325000000000) := rfl
  have hInt8 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076117925169320186783 : Int) * 243848915325000000000 = (5076117925169320186783 : Int) * 243848915325000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P01AtanArgument = q11EdgeS001G015082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P01AtanMagnitude = q11EdgeS001G015082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P01AtanMagnitude = N3.frac (5076117925169320186783) (243848915325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt5 : (1 : Int) * 243848915325000000000 < (5076117925169320186783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4832269009844320186782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 243848915325000000000 * (5076117925169320186783 : Int) = (243848915325000000000 : Int) * 1 * (5076117925169320186783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P01AtanMagnitude) = N3.frac (243848915325000000000) (5076117925169320186783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P01AtanReduced = N3.frac (243848915325000000000) (5076117925169320186783) := rfl
  have hInt14 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (243848915325000000000 : Int) * 5076117925169320186783 = (243848915325000000000 : Int) * 5076117925169320186783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P01AtanMagnitude) = q11EdgeS001G015082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P01AtanIndex_exact : atIdx q11EdgeS001G015082P01AtanReduced = q11EdgeS001G015082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P01AtanReduced = N3.frac (243848915325000000000) (5076117925169320186783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5076117925169320186783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5076117925169320186782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (243848915325000000000 : Int) * 8 < (1 : Int) * 5076117925169320186783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125326602569320186782 rfl
  have hBridge13 : q11EdgeS001G015082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P01AtanIndex]
theorem q11EdgeS001G015082P01AtanRatio_exact : (q11EdgeS001G015082P01AtanReduced - (q11EdgeS001G015082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P01AtanReduced * ((q11EdgeS001G015082P01AtanIndex : Rat) / 4)) = q11EdgeS001G015082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P01AtanReduced = N3.frac (243848915325000000000) (5076117925169320186783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((243848915325000000000 : Int) * 1 - (0 : Int) * 5076117925169320186783) * (5076117925169320186783 : Int) = (243848915325000000000 : Int) * 5076117925169320186783 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P01AtanReduced - ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (243848915325000000000) (5076117925169320186783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243848915325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5076117925169320186783 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P01AtanReduced * ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P01AtanReduced * ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (243848915325000000000 : Int) * 1 * (5076117925169320186783 : Int) = (243848915325000000000 : Int) * 5076117925169320186783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P01AtanReduced - ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P01AtanReduced * ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (243848915325000000000) (5076117925169320186783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P01AtanRatio = N3.frac (243848915325000000000) (5076117925169320186783) := rfl
  have hInt35 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5076117925169320186783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (243848915325000000000 : Int) * 5076117925169320186783 = (243848915325000000000 : Int) * 5076117925169320186783 := rfl
  have hBridge38 : ((q11EdgeS001G015082P01AtanReduced - ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P01AtanReduced * ((q11EdgeS001G015082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P01AtanDown_exact : rdn q11EdgeS001G015082P01AtanRatio = q11EdgeS001G015082P01AtanDown := by
  have hBridge1 : q11EdgeS001G015082P01AtanRatio = N3.frac (243848915325000000000) (5076117925169320186783) := rfl
  have hInt2 : 0 < (5076117925169320186783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52818851290 : Int) * 5076117925169320186783 ≤ (243848915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381071051113699499930 rfl
  have hInt4 : (243848915325000000000 : Int) * 1099511627776 < ((52818851290 : Int)+1) * 5076117925169320186783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4695046874055620686852 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P01AtanRatio) = N3.frac (52818851290) 1099511627776 := root129_rdn_cert (52818851290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52818851290 : Int) * 549755813888 = (26409425645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P01AtanRatio) = q11EdgeS001G015082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P01AtanUp_exact : rup q11EdgeS001G015082P01AtanRatio = q11EdgeS001G015082P01AtanUp := by
  have hBridge1 : q11EdgeS001G015082P01AtanRatio = N3.frac (243848915325000000000) (5076117925169320186783) := rfl
  have hInt2 : 0 < (5076117925169320186783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52818851291 : Int)-1) * 5076117925169320186783 < (243848915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381071051113699499929 rfl
  have hInt4 : (243848915325000000000 : Int) * 1099511627776 ≤ (52818851291 : Int) * 5076117925169320186783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4695046874055620686853 rfl
  have hBridge5 : (rup q11EdgeS001G015082P01AtanRatio) = N3.frac (52818851291) 1099511627776 := root129_rup_cert (52818851291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P01AtanUp = N3.frac (52818851291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52818851291 : Int) * 1099511627776 = (52818851291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P01AtanRatio) = q11EdgeS001G015082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P01AtanH0 : Rat := ((1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G015082P01AtanH1 : Rat := ((1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G015082P01AtanH2 : Rat := ((19100161671953008488645264855735563635484660466550541605095870442978548637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G015082P01AtanH3 : Rat := ((9026840914236880849644042693966024329912497793839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G015082P01AtanH4 : Rat := ((3318268884074141177447759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G015082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P01AtanP1 : Rat := ((697457762898783666025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G015082P01AtanP2 : Rat := ((486447331027775933263715950413338739300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G015082P01AtanP3 : Rat := ((339276467266716677760793866980018577087283063870017482073765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G015082P01AtanP4 : Rat := ((236631005864046618205108988910064355272358216524397790500032228344130037914125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G015082P01AtanP5 : Rat := ((165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G015082P01AtanP6 : Rat := ((115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G015082P01AtanH6_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 6 0 = q11EdgeS001G015082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P01AtanH5_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 5 1 = q11EdgeS001G015082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-697457762898783666025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH6)) = q11EdgeS001G015082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P01AtanDown ^ 2) 5 0 q11EdgeS001G015082P01AtanH6 q11EdgeS001G015082P01AtanH5 q11EdgeS001G015082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cbe89ef7263440ba : q11EdgeS001G015082P01AtanH4 = N3.frac (3318268884074141177447759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanH4_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 4 2 = q11EdgeS001G015082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH4 = N3.frac (3318268884074141177447759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cbe89ef7263440ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-697457762898783666025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-697457762898783666025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH5) = N3.frac (-697457762898783666025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-697457762898783666025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318268884074141177447759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH5)) = N3.frac (3318268884074141177447759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318268884074141177447759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318268884074141177447759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH5)) = q11EdgeS001G015082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P01AtanDown ^ 2) 4 1 q11EdgeS001G015082P01AtanH5 q11EdgeS001G015082P01AtanH4 q11EdgeS001G015082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f9a7bf760f518a21 : q11EdgeS001G015082P01AtanH3 = N3.frac (9026840914236880849644042693966024329912497793839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanH3_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 3 3 = q11EdgeS001G015082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH3 = N3.frac (9026840914236880849644042693966024329912497793839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f9a7bf760f518a21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P01AtanH4 = N3.frac (3318268884074141177447759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cbe89ef7263440ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-697457762898783666025 : Int) * (3318268884074141177447759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2314352392582993820179601209425264886940687975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH4) = N3.frac (-2314352392582993820179601209425264886940687975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2314352392582993820179601209425264886940687975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9026840914236880849644042693966024329912497793839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH4)) = N3.frac (9026840914236880849644042693966024329912497793839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9026840914236880849644042693966024329912497793839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9026840914236880849644042693966024329912497793839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH4)) = q11EdgeS001G015082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P01AtanDown ^ 2) 3 2 q11EdgeS001G015082P01AtanH4 q11EdgeS001G015082P01AtanH3 q11EdgeS001G015082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b0bad84f4d1019db : q11EdgeS001G015082P01AtanH2 = N3.frac (19100161671953008488645264855735563635484660466550541605095870442978548637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanH2_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 2 4 = q11EdgeS001G015082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH2 = N3.frac (19100161671953008488645264855735563635484660466550541605095870442978548637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0bad84f4d1019db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P01AtanH3 = N3.frac (9026840914236880849644042693966024329912497793839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f9a7bf760f518a21
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-697457762898783666025 : Int) * (9026840914236880849644042693966024329912497793839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6295840270086866024775678899270183741962720861153985162929341078619975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH3) = N3.frac (-6295840270086866024775678899270183741962720861153985162929341078619975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6295840270086866024775678899270183741962720861153985162929341078619975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19100161671953008488645264855735563635484660466550541605095870442978548637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH3)) = N3.frac (19100161671953008488645264855735563635484660466550541605095870442978548637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19100161671953008488645264855735563635484660466550541605095870442978548637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19100161671953008488645264855735563635484660466550541605095870442978548637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH3)) = q11EdgeS001G015082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P01AtanDown ^ 2) 2 3 q11EdgeS001G015082P01AtanH3 q11EdgeS001G015082P01AtanH2 q11EdgeS001G015082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a3f270a6a81c4f2 : q11EdgeS001G015082P01AtanH1 = N3.frac (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanH1_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 1 5 = q11EdgeS001G015082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH1 = N3.frac (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a3f270a6a81c4f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P01AtanH2 = N3.frac (19100161671953008488645264855735563635484660466550541605095870442978548637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0bad84f4d1019db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-697457762898783666025 : Int) * (19100161671953008488645264855735563635484660466550541605095870442978548637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2664311206145087359769129445826222961961763541320159303911347252875824280939774211679325391585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH2) = N3.frac (-2664311206145087359769129445826222961961763541320159303911347252875824280939774211679325391585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2664311206145087359769129445826222961961763541320159303911347252875824280939774211679325391585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH2)) = N3.frac (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH2)) = q11EdgeS001G015082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P01AtanDown ^ 2) 1 4 q11EdgeS001G015082P01AtanH2 q11EdgeS001G015082P01AtanH1 q11EdgeS001G015082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac6104ce18d587c5 : q11EdgeS001G015082P01AtanH0 = N3.frac (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanH0_exact : hsum (-q11EdgeS001G015082P01AtanDown ^ 2) 0 6 = q11EdgeS001G015082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge8 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (-697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P01AtanH0 = N3.frac (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac6104ce18d587c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P01AtanH1 = N3.frac (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a3f270a6a81c4f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-697457762898783666025 : Int) * (1924730240738113619801363738230605567949072395303940738577989478555455256403935097098102870242591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1342418047888842055248160598562324732267901082021710345258635455321306344932574937428880667131171152730552820074670775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH1) = N3.frac (-1342418047888842055248160598562324732267901082021710345258635455321306344932574937428880667131171152730552820074670775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1342418047888842055248160598562324732267901082021710345258635455321306344932574937428880667131171152730552820074670775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH1)) = N3.frac (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P01AtanDown ^ 2)) * q11EdgeS001G015082P01AtanH1)) = q11EdgeS001G015082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P01AtanDown ^ 2) 0 5 q11EdgeS001G015082P01AtanH1 q11EdgeS001G015082P01AtanH0 q11EdgeS001G015082P01AtanH1_exact hBridge33
theorem q11EdgeS001G015082P01AtanP0_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecc311659397b5d1 : q11EdgeS001G015082P01AtanP1 = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanP1_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP1 = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecc311659397b5d1
  have hBridge2 : q11EdgeS001G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge10 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (697457762898783666025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01AtanP0 * (q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697457762898783666025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (697457762898783666025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P01AtanP0 * (q11EdgeS001G015082P01AtanDown ^ 2)) = q11EdgeS001G015082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01AtanDown ^ 2) 0 q11EdgeS001G015082P01AtanP0 q11EdgeS001G015082P01AtanP1 q11EdgeS001G015082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5249ed8f7687fee9 : q11EdgeS001G015082P01AtanP2 = N3.frac (486447331027775933263715950413338739300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanP2_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP2 = N3.frac (486447331027775933263715950413338739300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5249ed8f7687fee9
  have hBridge2 : q11EdgeS001G015082P01AtanP1 = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecc311659397b5d1
  have hBridge3 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge10 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697457762898783666025 : Int) * (697457762898783666025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (486447331027775933263715950413338739300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01AtanP1 * (q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (486447331027775933263715950413338739300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486447331027775933263715950413338739300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (486447331027775933263715950413338739300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P01AtanP1 * (q11EdgeS001G015082P01AtanDown ^ 2)) = q11EdgeS001G015082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01AtanDown ^ 2) 1 q11EdgeS001G015082P01AtanP1 q11EdgeS001G015082P01AtanP2 q11EdgeS001G015082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9c3036411047973 : q11EdgeS001G015082P01AtanP3 = N3.frac (339276467266716677760793866980018577087283063870017482073765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanP3_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP3 = N3.frac (339276467266716677760793866980018577087283063870017482073765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9c3036411047973
  have hBridge2 : q11EdgeS001G015082P01AtanP2 = N3.frac (486447331027775933263715950413338739300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5249ed8f7687fee9
  have hBridge3 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge10 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (486447331027775933263715950413338739300625 : Int) * (697457762898783666025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (339276467266716677760793866980018577087283063870017482073765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01AtanP2 * (q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (339276467266716677760793866980018577087283063870017482073765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339276467266716677760793866980018577087283063870017482073765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (339276467266716677760793866980018577087283063870017482073765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P01AtanP2 * (q11EdgeS001G015082P01AtanDown ^ 2)) = q11EdgeS001G015082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01AtanDown ^ 2) 2 q11EdgeS001G015082P01AtanP2 q11EdgeS001G015082P01AtanP3 q11EdgeS001G015082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_014d376afc89cfcc : q11EdgeS001G015082P01AtanP4 = N3.frac (236631005864046618205108988910064355272358216524397790500032228344130037914125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanP4_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP4 = N3.frac (236631005864046618205108988910064355272358216524397790500032228344130037914125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_014d376afc89cfcc
  have hBridge2 : q11EdgeS001G015082P01AtanP3 = N3.frac (339276467266716677760793866980018577087283063870017482073765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9c3036411047973
  have hBridge3 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge10 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339276467266716677760793866980018577087283063870017482073765625 : Int) * (697457762898783666025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (236631005864046618205108988910064355272358216524397790500032228344130037914125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01AtanP3 * (q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (236631005864046618205108988910064355272358216524397790500032228344130037914125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236631005864046618205108988910064355272358216524397790500032228344130037914125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (236631005864046618205108988910064355272358216524397790500032228344130037914125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P01AtanP3 * (q11EdgeS001G015082P01AtanDown ^ 2)) = q11EdgeS001G015082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01AtanDown ^ 2) 3 q11EdgeS001G015082P01AtanP3 q11EdgeS001G015082P01AtanP4 q11EdgeS001G015082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f387a28db7137975 : q11EdgeS001G015082P01AtanP5 = N3.frac (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanP5_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP5 = N3.frac (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f387a28db7137975
  have hBridge2 : q11EdgeS001G015082P01AtanP4 = N3.frac (236631005864046618205108988910064355272358216524397790500032228344130037914125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_014d376afc89cfcc
  have hBridge3 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge10 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236631005864046618205108988910064355272358216524397790500032228344130037914125390625 : Int) * (697457762898783666025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01AtanP4 * (q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P01AtanP4 * (q11EdgeS001G015082P01AtanDown ^ 2)) = q11EdgeS001G015082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01AtanDown ^ 2) 4 q11EdgeS001G015082P01AtanP4 q11EdgeS001G015082P01AtanP5 q11EdgeS001G015082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b8246e8ec9a0f7c3 : q11EdgeS001G015082P01AtanP6 = N3.frac (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanP6_exact : (q11EdgeS001G015082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P01AtanP6 = N3.frac (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8246e8ec9a0f7c3
  have hBridge2 : q11EdgeS001G015082P01AtanP5 = N3.frac (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f387a28db7137975
  have hBridge3 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26409425645 : Int) * (26409425645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (697457762898783666025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P01AtanDown ^ 2) = (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanDown) := pow_two q11EdgeS001G015082P01AtanDown
  have hBridge10 : (q11EdgeS001G015082P01AtanDown ^ 2) = N3.frac (697457762898783666025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165040131982426913542674864623187666941500572409786056554726318909798786152348153898468143967472666015625 : Int) * (697457762898783666025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P01AtanP5 * (q11EdgeS001G015082P01AtanDown ^ 2)) = N3.frac (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P01AtanP5 * (q11EdgeS001G015082P01AtanDown ^ 2)) = q11EdgeS001G015082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P01AtanDown ^ 2) 5 q11EdgeS001G015082P01AtanP5 q11EdgeS001G015082P01AtanP6 q11EdgeS001G015082P01AtanP5_exact hBridge19
def q11EdgeS001G015082P01AtanSeries : QI := ⟨((181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Rat) / (9009 * 2 ^ 507)), ((181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G015082P01AtanShifted : QI := ⟨((181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Rat) / (9009 * 2 ^ 507)), ((181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G015082P01AtanPositive : QI := ⟨((548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G015082P01AtanValue : QI := ⟨((1674330548641 : Rat) / 1099511627776), ((1674330548643 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6ccef4160d2d7924 : q11EdgeS001G015082P01AtanSeries.lo = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c1cd1f2c114c47d : q11EdgeS001G015082P01AtanSeries.hi = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanSeries_exact : atser q11EdgeS001G015082P01AtanRatio = q11EdgeS001G015082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P01AtanRatio q11EdgeS001G015082P01AtanDown q11EdgeS001G015082P01AtanUp q11EdgeS001G015082P01AtanH0 q11EdgeS001G015082P01AtanP6 q11EdgeS001G015082P01AtanSeries
    q11EdgeS001G015082P01AtanDown_exact q11EdgeS001G015082P01AtanUp_exact q11EdgeS001G015082P01AtanH0_exact q11EdgeS001G015082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01AtanDown = N3.frac (26409425645) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082P01AtanUp = N3.frac (52818851291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P01AtanH0 = N3.frac (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac6104ce18d587c5
  have hBridge7 : q11EdgeS001G015082P01AtanP6 = N3.frac (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8246e8ec9a0f7c3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26409425645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26409425645 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (26409425645 : Int) * (1746215360774599099967751825923007234750628695041661780271584073609784945664511710100016656269524607348325011806013232457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (46116544730533624535282263744526643060943788638706146963320727498363822266967287123118185397011533197263410014584653626459242159765 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanH0) = N3.frac (46116544730533624535282263744526643060943788638706146963320727498363822266967287123118185397011533197263410014584653626459242159765) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26409425645 : Int) * (115108521240983473312457014804252478601669565669896913588568329405511443210435568775959644842853380502193840646753867431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) = N3.frac (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) / (13 : Rat)) = N3.frac (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((46116544730533624535282263744526643060943788638706146963320727498363822266967287123118185397011533197263410014584653626459242159765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanH0) - ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) / (13 : Rat))) = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((46116544730533624535282263744526643060943788638706146963320727498363822266967287123118185397011533197263410014584653626459242159765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3039949932819656165119175384731570063437745967418587154232285417436721512662638241651989903997944062009580993937424972552100206298828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (181192315317503980179929846784652777800770133510948473646091943508820621115128719639369193747333114240205209457462253526379030028893271230426857235541568705 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanH0) + ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) / (13 : Rat))) = N3.frac (181192315317503980179929846784652777800770133510948473646091943508820621115128719639369193747333114240205209457462253526379030028893271230426857235541568705) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52818851291 : Int) * 549755813888 - (26409425645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G015082P01AtanUp - q11EdgeS001G015082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((181192315317503980179929846784652777800770133510948473646091943508820621115128719639369193747333114240205209457462253526379030028893271230426857235541568705 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanH0) + ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P01AtanUp - q11EdgeS001G015082P01AtanDown)) = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P01AtanSeries.lo = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ccef4160d2d7924
  have hBridge52 : q11EdgeS001G015082P01AtanSeries.hi = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c1cd1f2c114c47d
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanH0) - ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) / (13 : Rat))) = q11EdgeS001G015082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanH0) + ((q11EdgeS001G015082P01AtanDown * q11EdgeS001G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P01AtanUp - q11EdgeS001G015082P01AtanDown)) = q11EdgeS001G015082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_83c0392a5e31bd4f : q11EdgeS001G015082P01AtanShifted.lo = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7237e9a05fe99b12 : q11EdgeS001G015082P01AtanShifted.hi = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanShifted_exact : atanS q11EdgeS001G015082P01AtanReduced = q11EdgeS001G015082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P01AtanReduced q11EdgeS001G015082P01AtanRatio q11EdgeS001G015082P01AtanIndex q11EdgeS001G015082P01AtanSeries q11EdgeS001G015082P01AtanShifted
    q11EdgeS001G015082P01AtanIndex_exact q11EdgeS001G015082P01AtanRatio_exact q11EdgeS001G015082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01AtanSeries.lo = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ccef4160d2d7924
  have hBridge5 : q11EdgeS001G015082P01AtanSeries.hi = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c1cd1f2c114c47d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P01AtanSeries.lo) = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P01AtanSeries.hi) = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P01AtanShifted.lo = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c0392a5e31bd4f
  have hBridge17 : q11EdgeS001G015082P01AtanShifted.hi = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7237e9a05fe99b12
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P01AtanSeries.lo) = q11EdgeS001G015082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P01AtanSeries.hi) = q11EdgeS001G015082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_34f26fb8466bc09a : q11EdgeS001G015082P01AtanPositive.lo = N3.frac (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f392594ec7eed54 : q11EdgeS001G015082P01AtanPositive.hi = N3.frac (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P01AtanPositive_exact : atanP q11EdgeS001G015082P01AtanMagnitude = q11EdgeS001G015082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P01AtanMagnitude q11EdgeS001G015082P01AtanReduced q11EdgeS001G015082P01AtanShifted q11EdgeS001G015082P01AtanPositive
    q11EdgeS001G015082P01AtanReduced_exact q11EdgeS001G015082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01AtanMagnitude = N3.frac (5076117925169320186783) (243848915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt7 : (1 : Int) * 243848915325000000000 < (5076117925169320186783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4832269009844320186782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P01AtanShifted.lo = N3.frac (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c0392a5e31bd4f
  have hBridge24 : q11EdgeS001G015082P01AtanShifted.hi = N3.frac (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7237e9a05fe99b12
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (181192315320937065225071054549852583641005318477805055758795645303021078274462822910246545855690516301057138066859089564278535920698091886297793290512805057 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P01AtanShifted.hi) = N3.frac (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (181192315317503975966559239896609332945593050272992365721376032666658825349181131072073177196916511310547202516311783581099772431622259273215971305365787455 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P01AtanShifted.lo) = N3.frac (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P01AtanPositive.lo = N3.frac (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34f26fb8466bc09a
  have hBridge46 : q11EdgeS001G015082P01AtanPositive.hi = N3.frac (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f392594ec7eed54
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P01AtanShifted.hi) = q11EdgeS001G015082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P01AtanShifted.lo) = q11EdgeS001G015082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P01AtanValue_exact : atanI q11EdgeS001G015082P01AtanArgument = q11EdgeS001G015082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P01AtanArgument q11EdgeS001G015082P01AtanMagnitude q11EdgeS001G015082P01AtanPositive q11EdgeS001G015082P01AtanValue
    q11EdgeS001G015082P01AtanMagnitude_exact q11EdgeS001G015082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01AtanArgument = N3.frac (5076117925169320186783) (243848915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt7 : (0 : Int) * 243848915325000000000 ≤ (5076117925169320186783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076117925169320186783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P01AtanPositive.lo = N3.frac (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34f26fb8466bc09a
  have hBridge10 : q11EdgeS001G015082P01AtanPositive.hi = N3.frac (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f392594ec7eed54
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674330548641 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 257897269679724399536235694399994143809179180614981811362430131580825202869613666851561065169651809679146594479666763294258173753685507337798078875003985742201263275114496 rfl
  have hInt13 : (548183361736769690403748408716553632863324115933300794893310225517765895194704132095103891063259186332658017100199823627923979114245731786529614671326887192128385491507471 : Int) * 1099511627776 < ((1674330548641 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102087788749674307823979466473050787371481563926057869893123725049766464266735369585736057166335379673543080047984465706254988651366757139953834028471214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P01AtanPositive.lo) = N3.frac (1674330548641) 1099511627776 := root129_rdn_cert (1674330548641 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674330548643 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 257897713462692936203673231158912884707062250761843867893208077151762147545394325143868516480867711998535522559075843744290270759927523526260390686443327210190240871350271 rfl
  have hInt17 : (548183361737097095310725623461562722299269580718990471952989661121838038193007819560455695134373938277397711592356454252343483270067642012217016106630481949766473669306097 : Int) * 1099511627776 ≤ (1674330548643 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102087344966705771156541929714132046473598493779195813362345779478829519590954711293428605855119477354154151968575385256222891645124740951491522217031872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G015082P01AtanPositive.hi) = N3.frac (1674330548643) 1099511627776 := root129_rup_cert (1674330548643 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P01AtanValue.lo = N3.frac (1674330548641) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082P01AtanValue.hi = N3.frac (1674330548643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674330548641 : Int) * 1099511627776 = (1674330548641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P01AtanPositive.lo) = q11EdgeS001G015082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674330548643 : Int) * 1099511627776 = (1674330548643 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P01AtanPositive.hi) = q11EdgeS001G015082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P01 : EV := ⟨⟨((-244296073047 : Rat) / 549755813888), ((-488592146091 : Rat) / 1099511627776)⟩, ⟨((97251252081 : Rat) / 137438953472), ((778010016649 : Rat) / 1099511627776)⟩, ⟨((1674330548641 : Rat) / 1099511627776), ((1674330548643 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082P01AtU_exact : edge q11EdgeS001G015082P01U q11EdgeS001G015082Y = q11EdgeS001G015082P01 := by
  refine q11Edge082_exact q11EdgeS001G015082P01U q11EdgeS001G015082Y q11EdgeS001G015082P01LogArgument q11EdgeS001G015082P01AtanArgument q11EdgeS001G015082P01LogValue q11EdgeS001G015082P01AtanValue q11EdgeS001G015082P01
    q11EdgeS001G015082P01LogArgument_exact q11EdgeS001G015082P01AtanArgument_exact q11EdgeS001G015082P01LogValue_exact q11EdgeS001G015082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P01U = N3.frac (5076117925169320186783) (2504535557560319522500) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (2504535557560319522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504535557560319522499 rfl
  have hInt18 : (0 : Int) * 2504535557560319522500 ≤ (5076117925169320186783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076117925169320186783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P01LogValue.lo = N3.frac (97251252081) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G015082P01LogValue.hi = N3.frac (778010016649) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (97251252081 : Int) * (137438953472 : Int) = (97251252081 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) = N3.frac (97251252081) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778010016649 : Int) * (1099511627776 : Int) = (778010016649 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) = N3.frac (778010016649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P01AtanValue.lo = N3.frac (1674330548641) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082P01AtanValue.hi = N3.frac (1674330548643) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((97251252081 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40187701391 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) - (1 : Rat)) = N3.frac (-40187701391) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076117925169320186783 : Int) * (-40187701391 : Int) * (344220745964502332686330757120000 : Int) = (-203997511402207122780903548915153 : Int) * 2504535557560319522500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) - (1 : Rat))) = N3.frac (-203997511402207122780903548915153) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1674330548641 : Int) * (8605518649112558317158268928 : Int) = (1275886525567562508822890625 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.lo) = N3.frac (1275886525567562508822890625) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203997511402207122780903548915153 : Int) * 8605518649112558317158268928 + (1275886525567562508822890625 : Int) * 344220745964502332686330757120000) * (344220745964502332686330757120000 : Int) = (-152962050379504622427987923915153 : Int) * 344220745964502332686330757120000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.lo)) = N3.frac (-152962050379504622427987923915153) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778010016649 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321501611127 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321501611127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076117925169320186783 : Int) * (-321501611127 : Int) * (2753765967716018661490646056960000 : Int) = (-1631980091212580864322059071134441 : Int) * 2504535557560319522500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1631980091212580864322059071134441) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1674330548643 : Int) * (8605518649112558317158268928 : Int) = (1275886525569086564543671875 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.hi) = N3.frac (1275886525569086564543671875) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1631980091212580864322059071134441 : Int) * 8605518649112558317158268928 + (1275886525569086564543671875 : Int) * 2753765967716018661490646056960000) * (2753765967716018661490646056960000 : Int) = (-1223696403030473163668084071134441 : Int) * 2753765967716018661490646056960000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.hi)) = N3.frac (-1223696403030473163668084071134441) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344220745964502332686330757120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-488592146094 : Int) * 344220745964502332686330757120000 ≤ (-152962050379504622427987923915153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150138715570229195159956747190272 rfl
  have hInt80 : (-152962050379504622427987923915153 : Int) * 1099511627776 < ((-488592146094 : Int)+1) * 344220745964502332686330757120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194082030394273137526374009929727 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.lo))) = N3.frac (-488592146094) 1099511627776 := root129_rdn_cert (-488592146094 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2753765967716018661490646056960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-488592146091 : Int)-1) * 2753765967716018661490646056960000 < (-1223696403030473163668084071134441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811057907456452721417874554486783 rfl
  have hInt84 : (-1223696403030473163668084071134441 : Int) * 1099511627776 ≤ (-488592146091 : Int) * 2753765967716018661490646056960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942708060259565940072771502473216 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.hi))) = N3.frac (-488592146091) 1099511627776 := root129_rup_cert (-488592146091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P01.g.lo = N3.frac (-244296073047) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-488592146094 : Int) * 549755813888 = (-244296073047 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.lo))) = q11EdgeS001G015082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P01.g.hi = N3.frac (-488592146091) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-488592146091 : Int) * 1099511627776 = (-488592146091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P01AtanValue.hi))) = q11EdgeS001G015082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P01.l.lo = N3.frac (97251252081) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (97251252081 : Int) * 137438953472 = (97251252081 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.lo) = q11EdgeS001G015082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P01.l.hi = N3.frac (778010016649) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778010016649 : Int) * 1099511627776 = (778010016649 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P01LogValue.hi) = q11EdgeS001G015082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P01.a.lo = N3.frac (1674330548641) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674330548641 : Int) * 1099511627776 = (1674330548641 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082P01AtanValue.lo = q11EdgeS001G015082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P01.a.hi = N3.frac (1674330548643) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674330548643 : Int) * 1099511627776 = (1674330548643 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082P01AtanValue.hi = q11EdgeS001G015082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P01_exact : edge (q11EdgeS001G015082X - pinnedEdge 1) q11EdgeS001G015082Y = q11EdgeS001G015082P01 := by
  rw [q11EdgeS001G015082P01U_exact]
  exact q11EdgeS001G015082P01AtU_exact

end Li2Lean.P0.Q11Data
end
