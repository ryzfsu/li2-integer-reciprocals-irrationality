/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082P08U : Rat := ((5773087198712146663511 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082P08LogArgument : Rat := ((33495439179286266468557188534705849458847121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082P08AtanArgument : Rat := ((117818106096166258439 : Rat) / 8337512150000000000)
theorem q11EdgeS001G006082P08U_exact : q11EdgeS001G006082X - pinnedEdge 8 = q11EdgeS001G006082P08U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (40 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (5773087198712146663511 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 8) = N3.frac (5773087198712146663511) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P08U = N3.frac (5773087198712146663511) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5773087198712146663511 : Int) * 5006365377294567445000 = (5773087198712146663511 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 8) = q11EdgeS001G006082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P08LogArgument_exact : q11EdgeS001G006082P08U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P08LogArgument := by
  have hBridge1 : q11EdgeS001G006082P08U = N3.frac (5773087198712146663511) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5773087198712146663511 : Int) * (5773087198712146663511 : Int) * (25063694290973776644765473509653828025000000 : Int) = (33328535803934060776934688534705849458847121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082P08U * q11EdgeS001G006082P08U) = N3.frac (33328535803934060776934688534705849458847121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08U ^ 2) = (q11EdgeS001G006082P08U * q11EdgeS001G006082P08U) := pow_two q11EdgeS001G006082P08U
  have hBridge8 : (q11EdgeS001G006082P08U ^ 2) = N3.frac (33328535803934060776934688534705849458847121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33328535803934060776934688534705849458847121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (33495439179286266468557188534705849458847121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P08U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P08LogArgument = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33495439179286266468557188534705849458847121 : Int) * 25063694290973776644765473509653828025000000 = (33495439179286266468557188534705849458847121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P08U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P08AtanArgument_exact : q11EdgeS001G006082P08U / q11EdgeS001G006082Y = q11EdgeS001G006082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P08U = N3.frac (5773087198712146663511) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8337512150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5773087198712146663511 : Int) * 1001273075458913489 * (8337512150000000000 : Int) = (117818106096166258439 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P08U / q11EdgeS001G006082Y) = N3.frac (117818106096166258439) (8337512150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P08AtanArgument = N3.frac (117818106096166258439) (8337512150000000000) := rfl
  have hInt10 : (8337512150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8337512150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (117818106096166258439 : Int) * 8337512150000000000 = (117818106096166258439 : Int) * 8337512150000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P08U / q11EdgeS001G006082Y) = q11EdgeS001G006082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P08LogK : Int := 1
def q11EdgeS001G006082P08LogDown : Rat := ((183675161907 : Rat) / 274877906944)
def q11EdgeS001G006082P08LogUp : Rat := ((734700647629 : Rat) / 1099511627776)
def q11EdgeS001G006082P08LogY : Rat := ((-91202745037 : Rat) / 458553068851)
theorem q11EdgeS001G006082P08LogK_exact : logRed q11EdgeS001G006082P08LogArgument = q11EdgeS001G006082P08LogK := by
  have hBridge1 : q11EdgeS001G006082P08LogArgument = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5545303088779426262558428843015483266520719 : Int) * 33495439179286266468557188534705849458847121 + (7410813433349735731086236833767666051709864 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P08LogArgument.num = (33495439179286266468557188534705849458847121 : Int) ∧ q11EdgeS001G006082P08LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (-5545303088779426262558428843015483266520719) (7410813433349735731086236833767666051709864) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33495439179286266468557188534705849458847121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33495439179286266468557188534705849458847121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33495439179286266468557188534705849458847121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33495439179286266468557188534705849458847121 : Int) * 1 * (25063694290973776644765473509653828025000000 : Int) = (33495439179286266468557188534705849458847121 : Int) * 25063694290973776644765473509653828025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P08LogArgument / pow2z (0 : Int)) = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt41 : (4 : Int) * 25063694290973776644765473509653828025000000 < (33495439179286266468557188534705849458847121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231540373963692826609671565502236276541362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33495439179286266468557188534705849458847121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G006082P08LogDown_exact : rdn (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK) = q11EdgeS001G006082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogArgument = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50127388581947553289530947019307656050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33495439179286266468557188534705849458847121 : Int) * 1 * (50127388581947553289530947019307656050000000 : Int) = (33495439179286266468557188534705849458847121 : Int) * 25063694290973776644765473509653828025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK) = N3.frac (33495439179286266468557188534705849458847121) (50127388581947553289530947019307656050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50127388581947553289530947019307656050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734700647628 : Int) * 50127388581947553289530947019307656050000000 ≤ (33495439179286266468557188534705849458847121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31768395376572920507061687732134385641232896 rfl
  have hInt18 : (33495439179286266468557188534705849458847121 : Int) * 1099511627776 < ((734700647628 : Int)+1) * 50127388581947553289530947019307656050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18358993205374632782469259287173270408767103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK)) = N3.frac (734700647628) 1099511627776 := root129_rdn_cert (734700647628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P08LogDown = N3.frac (183675161907) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734700647628 : Int) * 274877906944 = (183675161907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK)) = q11EdgeS001G006082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P08LogUp_exact : rup (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK) = q11EdgeS001G006082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogArgument = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50127388581947553289530947019307656050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33495439179286266468557188534705849458847121 : Int) * 1 * (50127388581947553289530947019307656050000000 : Int) = (33495439179286266468557188534705849458847121 : Int) * 25063694290973776644765473509653828025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK) = N3.frac (33495439179286266468557188534705849458847121) (50127388581947553289530947019307656050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50127388581947553289530947019307656050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734700647629 : Int)-1) * 50127388581947553289530947019307656050000000 < (33495439179286266468557188534705849458847121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31768395376572920507061687732134385641232895 rfl
  have hInt18 : (33495439179286266468557188534705849458847121 : Int) * 1099511627776 ≤ (734700647629 : Int) * 50127388581947553289530947019307656050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18358993205374632782469259287173270408767104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK)) = N3.frac (734700647629) 1099511627776 := root129_rup_cert (734700647629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P08LogUp = N3.frac (734700647629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734700647629 : Int) * 1099511627776 = (734700647629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P08LogArgument / pow2z q11EdgeS001G006082P08LogK)) = q11EdgeS001G006082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P08LogY_exact : logCoordinate q11EdgeS001G006082P08LogDown = q11EdgeS001G006082P08LogY := by
  have hBridge1 : q11EdgeS001G006082P08LogDown = N3.frac (183675161907) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183675161907 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91202745037 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P08LogDown - (1 : Rat)) = N3.frac (-91202745037) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183675161907 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458553068851 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P08LogDown + (1 : Rat)) = N3.frac (458553068851) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91202745037 : Int) * 274877906944 * (458553068851 : Int) = (-91202745037 : Int) * 274877906944 * (458553068851 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P08LogDown - (1 : Rat)) / (q11EdgeS001G006082P08LogDown + (1 : Rat))) = N3.frac (-91202745037) (458553068851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P08LogDown = ((q11EdgeS001G006082P08LogDown - (1 : Rat)) / (q11EdgeS001G006082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P08LogDown = N3.frac (-91202745037) (458553068851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt23 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91202745037 : Int) * 458553068851 = (-91202745037 : Int) * 458553068851 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P08LogDown = q11EdgeS001G006082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P08LogH0 : Rat := ((1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508 : Rat) / 1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465)
def q11EdgeS001G006082P08LogH1 : Rat := ((2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347 : Rat) / 6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465)
def q11EdgeS001G006082P08LogH2 : Rat := ((6630571426786708665025926057461923498508670814863862202134098666473423968 : Rat) / 32213718902671118461567662776868687542419510837718146535124411952269582465)
def q11EdgeS001G006082P08LogH3 : Rat := ((4516205464194022712282279132435262356804870549855 : Rat) / 30640203951668818687923345268082968216103333557893)
def q11EdgeS001G006082P08LogH4 : Rat := ((2387841552799925664244532 : Rat) / 20816820778314324699559899)
def q11EdgeS001G006082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P08LogP1 : Rat := ((8317940702284028131369 : Rat) / 210270916952669946460201)
def q11EdgeS001G006082P08LogP2 : Rat := ((69188137526713311112935088141484965921814161 : Rat) / 44213858516116621483294870516714239850076960401)
def q11EdgeS001G006082P08LogP3 : Rat := ((575502825248673640206085455411601027571960245421460542703312516409 : Rat) / 9296888572199456987465414942819246043988314816080273170310075599500601)
def q11EdgeS001G006082P08LogP4 : Rat := ((4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921 : Rat) / 1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801)
def q11EdgeS001G006082P08LogP5 : Rat := ((39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849 : Rat) / 411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001)
def q11EdgeS001G006082P08LogP6 : Rat := ((331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281 : Rat) / 86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201)
theorem q11EdgeS001G006082P08LogH6_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 6 0 = q11EdgeS001G006082P08LogH6 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P08LogH5_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 5 1 = q11EdgeS001G006082P08LogH5 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317940702284028131369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210270916952669946460201 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH6)) = q11EdgeS001G006082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 5 0 q11EdgeS001G006082P08LogH6 q11EdgeS001G006082P08LogH5 q11EdgeS001G006082P08LogH6_exact hBridge32
theorem q11EdgeS001G006082P08LogH4_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 4 2 = q11EdgeS001G006082P08LogH4 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH4 = N3.frac (2387841552799925664244532) (20816820778314324699559899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2312980086479369411062211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317940702284028131369 : Int) * (1 : Int) * (2312980086479369411062211 : Int) = (8317940702284028131369 : Int) * 210270916952669946460201 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH5) = N3.frac (8317940702284028131369) (2312980086479369411062211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2312980086479369411062211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20816820778314324699559899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2312980086479369411062211 + (8317940702284028131369 : Int) * 9) * (20816820778314324699559899 : Int) = (2387841552799925664244532 : Int) * 9 * 2312980086479369411062211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH5)) = N3.frac (2387841552799925664244532) (20816820778314324699559899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20816820778314324699559899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20816820778314324699559899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2387841552799925664244532 : Int) * 20816820778314324699559899 = (2387841552799925664244532 : Int) * 20816820778314324699559899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH5)) = q11EdgeS001G006082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 4 1 q11EdgeS001G006082P08LogH5 q11EdgeS001G006082P08LogH4 q11EdgeS001G006082P08LogH5_exact hBridge32
theorem q11EdgeS001G006082P08LogH3_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 3 3 = q11EdgeS001G006082P08LogH3 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH3 = N3.frac (4516205464194022712282279132435262356804870549855) (30640203951668818687923345268082968216103333557893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P08LogH4 = N3.frac (2387841552799925664244532) (20816820778314324699559899) := rfl
  have hInt19 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20816820778314324699559899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4377171993095545526846192181154709745157619079699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317940702284028131369 : Int) * (2387841552799925664244532 : Int) * (4377171993095545526846192181154709745157619079699 : Int) = (19861924442639597919440993040078944521035924308 : Int) * 210270916952669946460201 * 20816820778314324699559899 := rfl
  have hBridge23 : ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH4) = N3.frac (19861924442639597919440993040078944521035924308) (4377171993095545526846192181154709745157619079699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4377171993095545526846192181154709745157619079699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30640203951668818687923345268082968216103333557893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4377171993095545526846192181154709745157619079699 + (19861924442639597919440993040078944521035924308 : Int) * 7) * (30640203951668818687923345268082968216103333557893 : Int) = (4516205464194022712282279132435262356804870549855 : Int) * 7 * 4377171993095545526846192181154709745157619079699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH4)) = N3.frac (4516205464194022712282279132435262356804870549855) (30640203951668818687923345268082968216103333557893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30640203951668818687923345268082968216103333557893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30640203951668818687923345268082968216103333557893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4516205464194022712282279132435262356804870549855 : Int) * 30640203951668818687923345268082968216103333557893 = (4516205464194022712282279132435262356804870549855 : Int) * 30640203951668818687923345268082968216103333557893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH4)) = q11EdgeS001G006082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 3 2 q11EdgeS001G006082P08LogH4 q11EdgeS001G006082P08LogH3 q11EdgeS001G006082P08LogH4_exact hBridge32
theorem q11EdgeS001G006082P08LogH2_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 2 4 = q11EdgeS001G006082P08LogH2 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH2 = N3.frac (6630571426786708665025926057461923498508670814863862202134098666473423968) (32213718902671118461567662776868687542419510837718146535124411952269582465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P08LogH3 = N3.frac (4516205464194022712282279132435262356804870549855) (30640203951668818687923345268082968216103333557893) := rfl
  have hInt19 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30640203951668818687923345268082968216103333557893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6442743780534223692313532555373737508483902167543629307024882390453916493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317940702284028131369 : Int) * (4516205464194022712282279132435262356804870549855 : Int) * (6442743780534223692313532555373737508483902167543629307024882390453916493 : Int) = (37565529250496994542478700417637198004953729464046579021843255203901495 : Int) * 210270916952669946460201 * 30640203951668818687923345268082968216103333557893 := rfl
  have hBridge23 : ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH3) = N3.frac (37565529250496994542478700417637198004953729464046579021843255203901495) (6442743780534223692313532555373737508483902167543629307024882390453916493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6442743780534223692313532555373737508483902167543629307024882390453916493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32213718902671118461567662776868687542419510837718146535124411952269582465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6442743780534223692313532555373737508483902167543629307024882390453916493 + (37565529250496994542478700417637198004953729464046579021843255203901495 : Int) * 5) * (32213718902671118461567662776868687542419510837718146535124411952269582465 : Int) = (6630571426786708665025926057461923498508670814863862202134098666473423968 : Int) * 5 * 6442743780534223692313532555373737508483902167543629307024882390453916493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH3)) = N3.frac (6630571426786708665025926057461923498508670814863862202134098666473423968) (32213718902671118461567662776868687542419510837718146535124411952269582465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32213718902671118461567662776868687542419510837718146535124411952269582465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32213718902671118461567662776868687542419510837718146535124411952269582465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6630571426786708665025926057461923498508670814863862202134098666473423968 : Int) * 32213718902671118461567662776868687542419510837718146535124411952269582465 = (6630571426786708665025926057461923498508670814863862202134098666473423968 : Int) * 32213718902671118461567662776868687542419510837718146535124411952269582465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH3)) = q11EdgeS001G006082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 2 3 q11EdgeS001G006082P08LogH3 q11EdgeS001G006082P08LogH2 q11EdgeS001G006082P08LogH3_exact hBridge32
theorem q11EdgeS001G006082P08LogH1_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 1 5 = q11EdgeS001G006082P08LogH1 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH1 = N3.frac (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347) (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P08LogH2 = N3.frac (6630571426786708665025926057461923498508670814863862202134098666473423968) (32213718902671118461567662776868687542419510837718146535124411952269582465) := rfl
  have hInt19 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32213718902671118461567662776868687542419510837718146535124411952269582465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317940702284028131369 : Int) * (6630571426786708665025926057461923498508670814863862202134098666473423968 : Int) * (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) = (55152699950270645889694147292858038625495184721025474829840299891341673432925066914730337252192 : Int) * 210270916952669946460201 * 32213718902671118461567662776868687542419510837718146535124411952269582465 := rfl
  have hBridge23 : ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH2) = N3.frac (55152699950270645889694147292858038625495184721025474829840299891341673432925066914730337252192) (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 + (55152699950270645889694147292858038625495184721025474829840299891341673432925066914730337252192 : Int) * 3) * (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) = (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347 : Int) * 3 * 6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH2)) = N3.frac (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347) (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347 : Int) * 6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 = (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347 : Int) * 6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH2)) = q11EdgeS001G006082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 1 4 q11EdgeS001G006082P08LogH2 q11EdgeS001G006082P08LogH1 q11EdgeS001G006082P08LogH2_exact hBridge32
theorem q11EdgeS001G006082P08LogH0_exact : hsum (q11EdgeS001G006082P08LogY ^ 2) 0 6 = q11EdgeS001G006082P08LogH0 := by
  have hBridge1 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt2 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge6 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge8 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P08LogH0 = N3.frac (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508) (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P08LogH1 = N3.frac (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347) (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465) := rfl
  have hInt19 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317940702284028131369 : Int) * (2313022103990341575206361674406425472418809180662471140358906634901629265204356783321567340577347 : Int) * (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) = (19239580704063902149303359336907973014304826293381517442443447994168146602664717313049857725706615187258076678021498043 : Int) * 210270916952669946460201 * 6773608212120212787950002581340702301379941987824336996587199005030862775314295149220511009975465 := rfl
  have hBridge23 : ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH1) = N3.frac (19239580704063902149303359336907973014304826293381517442443447994168146602664717313049857725706615187258076678021498043) (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 + (19239580704063902149303359336907973014304826293381517442443447994168146602664717313049857725706615187258076678021498043 : Int) * 1) * (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) = (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508 : Int) * 1 * 1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH1)) = N3.frac (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508) (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508 : Int) * 1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 = (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508 : Int) * 1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P08LogY ^ 2) * q11EdgeS001G006082P08LogH1)) = q11EdgeS001G006082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 0 5 q11EdgeS001G006082P08LogH1 q11EdgeS001G006082P08LogH0 q11EdgeS001G006082P08LogH1_exact hBridge32
theorem q11EdgeS001G006082P08LogP0_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P08LogP0 := by
  have hBridge1 : q11EdgeS001G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P08LogP1_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P08LogP1 := by
  have hBridge1 : q11EdgeS001G006082P08LogP1 = N3.frac (8317940702284028131369) (210270916952669946460201) := rfl
  have hBridge2 : q11EdgeS001G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt4 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge8 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge10 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8317940702284028131369 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 1 * 210270916952669946460201 := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogP0 * (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8317940702284028131369 : Int) * 210270916952669946460201 = (8317940702284028131369 : Int) * 210270916952669946460201 := rfl
  have hBridge19 : (q11EdgeS001G006082P08LogP0 * (q11EdgeS001G006082P08LogY ^ 2)) = q11EdgeS001G006082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 0 q11EdgeS001G006082P08LogP0 q11EdgeS001G006082P08LogP1 q11EdgeS001G006082P08LogP0_exact hBridge19
theorem q11EdgeS001G006082P08LogP2_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P08LogP2 := by
  have hBridge1 : q11EdgeS001G006082P08LogP2 = N3.frac (69188137526713311112935088141484965921814161) (44213858516116621483294870516714239850076960401) := rfl
  have hBridge2 : q11EdgeS001G006082P08LogP1 = N3.frac (8317940702284028131369) (210270916952669946460201) := rfl
  have hBridge3 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt4 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge8 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge10 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge9.trans hBridge8
  have hInt11 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44213858516116621483294870516714239850076960401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8317940702284028131369 : Int) * (8317940702284028131369 : Int) * (44213858516116621483294870516714239850076960401 : Int) = (69188137526713311112935088141484965921814161 : Int) * 210270916952669946460201 * 210270916952669946460201 := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogP1 * (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (69188137526713311112935088141484965921814161) (44213858516116621483294870516714239850076960401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44213858516116621483294870516714239850076960401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44213858516116621483294870516714239850076960401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69188137526713311112935088141484965921814161 : Int) * 44213858516116621483294870516714239850076960401 = (69188137526713311112935088141484965921814161 : Int) * 44213858516116621483294870516714239850076960401 := rfl
  have hBridge19 : (q11EdgeS001G006082P08LogP1 * (q11EdgeS001G006082P08LogY ^ 2)) = q11EdgeS001G006082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 1 q11EdgeS001G006082P08LogP1 q11EdgeS001G006082P08LogP2 q11EdgeS001G006082P08LogP1_exact hBridge19
theorem q11EdgeS001G006082P08LogP3_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P08LogP3 := by
  have hBridge1 : q11EdgeS001G006082P08LogP3 = N3.frac (575502825248673640206085455411601027571960245421460542703312516409) (9296888572199456987465414942819246043988314816080273170310075599500601) := rfl
  have hBridge2 : q11EdgeS001G006082P08LogP2 = N3.frac (69188137526713311112935088141484965921814161) (44213858516116621483294870516714239850076960401) := rfl
  have hBridge3 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt4 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge8 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge10 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge9.trans hBridge8
  have hInt11 : (44213858516116621483294870516714239850076960401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9296888572199456987465414942819246043988314816080273170310075599500601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69188137526713311112935088141484965921814161 : Int) * (8317940702284028131369 : Int) * (9296888572199456987465414942819246043988314816080273170310075599500601 : Int) = (575502825248673640206085455411601027571960245421460542703312516409 : Int) * 44213858516116621483294870516714239850076960401 * 210270916952669946460201 := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogP2 * (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (575502825248673640206085455411601027571960245421460542703312516409) (9296888572199456987465414942819246043988314816080273170310075599500601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9296888572199456987465414942819246043988314816080273170310075599500601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9296888572199456987465414942819246043988314816080273170310075599500601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575502825248673640206085455411601027571960245421460542703312516409 : Int) * 9296888572199456987465414942819246043988314816080273170310075599500601 = (575502825248673640206085455411601027571960245421460542703312516409 : Int) * 9296888572199456987465414942819246043988314816080273170310075599500601 := rfl
  have hBridge19 : (q11EdgeS001G006082P08LogP2 * (q11EdgeS001G006082P08LogY ^ 2)) = q11EdgeS001G006082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 2 q11EdgeS001G006082P08LogP2 q11EdgeS001G006082P08LogP3 q11EdgeS001G006082P08LogP2_exact hBridge19
theorem q11EdgeS001G006082P08LogP4_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P08LogP4 := by
  have hBridge1 : q11EdgeS001G006082P08LogP4 = N3.frac (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921) (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801) := rfl
  have hBridge2 : q11EdgeS001G006082P08LogP3 = N3.frac (575502825248673640206085455411601027571960245421460542703312516409) (9296888572199456987465414942819246043988314816080273170310075599500601) := rfl
  have hBridge3 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt4 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge8 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge10 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge9.trans hBridge8
  have hInt11 : (9296888572199456987465414942819246043988314816080273170310075599500601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575502825248673640206085455411601027571960245421460542703312516409 : Int) * (8317940702284028131369 : Int) * (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 : Int) = (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921 : Int) * 9296888572199456987465414942819246043988314816080273170310075599500601 * 210270916952669946460201 := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogP3 * (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921) (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921 : Int) * 1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 = (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921 : Int) * 1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 := rfl
  have hBridge19 : (q11EdgeS001G006082P08LogP3 * (q11EdgeS001G006082P08LogY ^ 2)) = q11EdgeS001G006082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 3 q11EdgeS001G006082P08LogP3 q11EdgeS001G006082P08LogP4 q11EdgeS001G006082P08LogP3_exact hBridge19
theorem q11EdgeS001G006082P08LogP5_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P08LogP5 := by
  have hBridge1 : q11EdgeS001G006082P08LogP5 = N3.frac (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849) (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001) := rfl
  have hBridge2 : q11EdgeS001G006082P08LogP4 = N3.frac (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921) (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801) := rfl
  have hBridge3 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt4 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge8 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge10 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge9.trans hBridge8
  have hInt11 : (1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4786998374415394735437662804431823830188718767942899908126304366259250460920077420133921 : Int) * (8317940702284028131369 : Int) * (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 : Int) = (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849 : Int) * 1954865284883178293780664525639452323630574888260991918206983839835746832702538282603322080801 * 210270916952669946460201 := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogP4 * (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849) (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849 : Int) * 411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 = (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849 : Int) * 411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 := rfl
  have hBridge19 : (q11EdgeS001G006082P08LogP4 * (q11EdgeS001G006082P08LogY ^ 2)) = q11EdgeS001G006082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 4 q11EdgeS001G006082P08LogP4 q11EdgeS001G006082P08LogP5 q11EdgeS001G006082P08LogP4_exact hBridge19
theorem q11EdgeS001G006082P08LogP6_exact : (q11EdgeS001G006082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P08LogP6 := by
  have hBridge1 : q11EdgeS001G006082P08LogP6 = N3.frac (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281) (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201) := rfl
  have hBridge2 : q11EdgeS001G006082P08LogP5 = N3.frac (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849) (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001) := rfl
  have hBridge3 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hInt4 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge8 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge10 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge9.trans hBridge8
  have hInt11 : (411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39817968620317289528445102409227812911947767195348646119998929445944250900083733022948777326847989919361067849 : Int) * (8317940702284028131369 : Int) * (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 : Int) = (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281 : Int) * 411051315971328259111140473307834469289337683347752319245648968376740229326427234264716106480232690045627731652701001 * 210270916952669946460201 := rfl
  have hBridge15 : (q11EdgeS001G006082P08LogP5 * (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281) (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281 : Int) * 86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 = (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281 : Int) * 86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 := rfl
  have hBridge19 : (q11EdgeS001G006082P08LogP5 * (q11EdgeS001G006082P08LogY ^ 2)) = q11EdgeS001G006082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08LogY ^ 2) 5 q11EdgeS001G006082P08LogP5 q11EdgeS001G006082P08LogP6 q11EdgeS001G006082P08LogP5_exact hBridge19
def q11EdgeS001G006082P08LogPositive : QI := ⟨((39855774749 : Rat) / 137438953472), ((318846201485 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P08LogPositive_exact : logPos q11EdgeS001G006082P08LogArgument q11EdgeS001G006082P08LogK = q11EdgeS001G006082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P08LogArgument q11EdgeS001G006082P08LogK q11EdgeS001G006082P08LogDown q11EdgeS001G006082P08LogUp q11EdgeS001G006082P08LogY q11EdgeS001G006082P08LogH0 q11EdgeS001G006082P08LogP6 q11EdgeS001G006082P08LogPositive
    q11EdgeS001G006082P08LogDown_exact q11EdgeS001G006082P08LogUp_exact q11EdgeS001G006082P08LogY_exact q11EdgeS001G006082P08LogH0_exact q11EdgeS001G006082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08LogDown = N3.frac (183675161907) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G006082P08LogUp = N3.frac (734700647629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P08LogY = N3.frac (-91202745037) (458553068851) := rfl
  have hBridge7 : q11EdgeS001G006082P08LogH0 = N3.frac (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508) (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465) := rfl
  have hBridge8 : q11EdgeS001G006082P08LogP6 = N3.frac (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281) (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183675161907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183675161906 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458553068851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458553068850 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91202745037 : Int) * 1 < (0 : Int) * 458553068851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91202745036 rfl
  have hBridge16 : q11EdgeS001G006082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082P08LogY) = N3.frac (91202745037) (458553068851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91202745037) (458553068851))
  have hInt18 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91202745037 : Int) * (1443532390544716319969405099348554409101859899093343303628617123419573041218735084040291166679712886195358166854630466508 : Int) * (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) = (-131654116567500872077662564916453862567839120539504736784752044444127681653670987617373443109933124200038647864538566679781491720796 : Int) * 458553068851 * 1424292809840652417820101740011646436087555072799961786186173675425404894616070366727241308954006271008100090176608968465 := rfl
  have hBridge22 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0) = N3.frac (-131654116567500872077662564916453862567839120539504736784752044444127681653670987617373443109933124200038647864538566679781491720796) (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131654116567500872077662564916453862567839120539504736784752044444127681653670987617373443109933124200038647864538566679781491720796 : Int) * (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) = (-263308233135001744155325129832907725135678241079009473569504088888255363307341975234746886219866248400077295729077133359562983441592 : Int) * 1 * 653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) = N3.frac (-263308233135001744155325129832907725135678241079009473569504088888255363307341975234746886219866248400077295729077133359562983441592) (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39633721725511514812722043551132214813955781079727068136681023706142251259246714737301320517203124531719392479506452675793739427291841296641188771050051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91202745037 : Int) * (331203501869205389945110102894921499020124290495814143492760185380773341455518634198586414004265671535487033626890563093559894255281 : Int) * (39633721725511514812722043551132214813955781079727068136681023706142251259246714737301320517203124531719392479506452675793739427291841296641188771050051 : Int) = (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * 458553068851 * 86432137123892857958785309944117342709637965902400546480997830006478329622109640380567722105699646130748368741128106195755997111120599361201 := rfl
  have hBridge32 : ((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) = N3.frac (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397) (39633721725511514812722043551132214813955781079727068136681023706142251259246714737301320517203124531719392479506452675793739427291841296641188771050051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458553068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91202745037 : Int) * (-91202745037 : Int) * (210270916952669946460201 : Int) = (8317940702284028131369 : Int) * 458553068851 * 458553068851 := rfl
  have hBridge37 : (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) = N3.frac (8317940702284028131369) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082P08LogY ^ 2) = (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogY) := pow_two q11EdgeS001G006082P08LogY
  have hBridge39 : (q11EdgeS001G006082P08LogY ^ 2) = N3.frac (8317940702284028131369) (210270916952669946460201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210270916952669946460201 - (8317940702284028131369 : Int) * 1) * (210270916952669946460201 : Int) = (201952976250385918328832 : Int) * 1 * 210270916952669946460201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2)) = N3.frac (201952976250385918328832) (210270916952669946460201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39633721725511514812722043551132214813955781079727068136681023706142251259246714737301320517203124531719392479506452675793739427291841296641188771050051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210270916952669946460201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38065882711436939310541454764411510408833937476296502919824420567488829376626271792527324760985248610048370086249288971707261779401764724128842652844032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201952976250385918328832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * 210270916952669946460201 * (38065882711436939310541454764411510408833937476296502919824420567488829376626271792527324760985248610048370086249288971707261779401764724128842652844032 : Int) = (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * 39633721725511514812722043551132214813955781079727068136681023706142251259246714737301320517203124531719392479506452675793739427291841296641188771050051 * (201952976250385918328832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))) = N3.frac (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397) (38065882711436939310541454764411510408833937476296502919824420567488829376626271792527324760985248610048370086249288971707261779401764724128842652844032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38065882711436939310541454764411510408833937476296502919824420567488829376626271792527324760985248610048370086249288971707261779401764724128842652844032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * (19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 : Int) = (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * 1 * 38065882711436939310541454764411510408833937476296502919824420567488829376626271792527324760985248610048370086249288971707261779401764724128842652844032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2)))) = N3.frac (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397) (19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G006082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G006082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G006082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734700647629 : Int) * 274877906944 - (183675161907 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G006082P08LogUp - q11EdgeS001G006082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734700647628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183675161907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734700647628 : Int) = (1 : Int) * 1099511627776 * (183675161907 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082P08LogUp - q11EdgeS001G006082P08LogDown) / q11EdgeS001G006082P08LogDown) = N3.frac (1) (734700647628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263308233135001744155325129832907725135678241079009473569504088888255363307341975234746886219866248400077295729077133359562983441592 : Int) * 19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 - (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * 653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715) * (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 : Int) = (-2954215642343127706179736390950388152504951516132329358537507659659618360633969756489123401217472711016169619781975705230779050847401328823635018149390653 : Int) * 653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 * 19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) = N3.frac (-2954215642343127706179736390950388152504951516132329358537507659659618360633969756489123401217472711016169619781975705230779050847401328823635018149390653) (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2954215642343127706179736390950388152504951516132329358537507659659618360633969756489123401217472711016169619781975705230779050847401328823635018149390653 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160) * (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 : Int) = (202650715682153971609503160230598888628283695161888095815573731799807189381492535859794350923860110526348389969084588913116962857332043193758242260510729464315803819347 : Int) * 7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogK : Rat) * L2.lo)) = N3.frac (202650715682153971609503160230598888628283695161888095815573731799807189381492535859794350923860110526348389969084588913116962857332043193758242260510729464315803819347) (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2442560807317203605759743347383071917900177654729025604022066986413866551666852440020503338829886785811437080534329375684549297511613236464934070224158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263308233135001744155325129832907725135678241079009473569504088888255363307341975234746886219866248400077295729077133359562983441592 : Int) * 19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 + (30206668536338692100950040139218361077262240998140259644708739842667525822654208471416145542243168271462612225492745412923305012453074033790397 : Int) * 653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715) * (2442560807317203605759743347383071917900177654729025604022066986413866551666852440020503338829886785811437080534329375684549297511613236464934070224158720 : Int) = (-984738539694664311066314491072952415102271162213467929989835911077962893926658291015127626075680214496310016918588097200455027632152156411589337376928321 : Int) * 653113838894844938487420732519385409749125412361895194291197438091589417355435314084937503482077800381863085829453881066235232783715 * 19032941355718469655270727382205755204416968738148251459912210283744414688313135896263662380492624305024185043124644485853630889700882362064421326422016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) = N3.frac (-984738539694664311066314491072952415102271162213467929989835911077962893926658291015127626075680214496310016918588097200455027632152156411589337376928321) (2442560807317203605759743347383071917900177654729025604022066986413866551666852440020503338829886785811437080534329375684549297511613236464934070224158720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2442560807317203605759743347383071917900177654729025604022066986413866551666852440020503338829886785811437080534329375684549297511613236464934070224158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734700647628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-984738539694664311066314491072952415102271162213467929989835911077962893926658291015127626075680214496310016918588097200455027632152156411589337376928321 : Int) * 734700647628 + (1 : Int) * 2442560807317203605759743347383071917900177654729025604022066986413866551666852440020503338829886785811437080534329375684549297511613236464934070224158720) * (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 : Int) = (-2954215619074019235141633706840920876405255712343898711887030030207896650145193144333556071180504484400363258667701293325144121286786233022682668250306243 : Int) * 2442560807317203605759743347383071917900177654729025604022066986413866551666852440020503338829886785811437080534329375684549297511613236464934070224158720 * 734700647628 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogUp - q11EdgeS001G006082P08LogDown) / q11EdgeS001G006082P08LogDown)) = N3.frac (-2954215619074019235141633706840920876405255712343898711887030030207896650145193144333556071180504484400363258667701293325144121286786233022682668250306243) (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2954215619074019235141633706840920876405255712343898711887030030207896650145193144333556071180504484400363258667701293325144121286786233022682668250306243 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160) * (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 : Int) = (202650717901269083060216352839567517217625338860635717581108911168389799254390905945969213756117265366423679803179978495089966321288693348635523238867972974504364516013 : Int) * 7327682421951610817279230042149215753700532964187076812066200959241599655000557320061510016489660357434311241602988127053647892534839709394802210672476160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogUp - q11EdgeS001G006082P08LogDown) / q11EdgeS001G006082P08LogDown)) + ((q11EdgeS001G006082P08LogK : Rat) * L2.hi)) = N3.frac (202650717901269083060216352839567517217625338860635717581108911168389799254390905945969213756117265366423679803179978495089966321288693348635523238867972974504364516013) (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318846197992 : Int) * 698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 ≤ (202650715682153971609503160230598888628283695161888095815573731799807189381492535859794350923860110526348389969084588913116962857332043193758242260510729464315803819347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682046827886931749906127934683960895771752864558969802326930964813781026075723950684553946435682853361164614108070049871299969338513472978971953751033963532097811382272 rfl
  have hInt115 : (202650715682153971609503160230598888628283695161888095815573731799807189381492535859794350923860110526348389969084588913116962857332043193758242260510729464315803819347 : Int) * 1099511627776 < ((318846197992 : Int)+1) * 698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16775424572747931612353323913338275075237049780770646821838505328736030866315283482689058982108547303576066739382888881222298244841449257928586664966036467902188617727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogK : Rat) * L2.lo))) = N3.frac (318846197992) 1099511627776 := root129_rdn_cert (318846197992 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318846201485 : Int)-1) * 698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 < (202650717901269083060216352839567517217625338860635717581108911168389799254390905945969213756117265366423679803179978495089966321288693348635523238867972974504364516013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337609652178803088974481989700657605476382970217673458166338482421073544942107064740564985941770615967913878534417150406204525552406735756779459406870375817908047577087 rfl
  have hInt119 : (202650717901269083060216352839567517217625338860635717581108911168389799254390905945969213756117265366423679803179978495089966321288693348635523238867972974504364516013 : Int) * 1099511627776 ≤ (318846201485 : Int) * 698822252459679681518481258597299170846989914339740449148769470142517056942039234167243005417791400664740680847452938752522267583354922236900540416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361212600280876592543999268896641565370606944122066990982430987721443511999932169426678019476020784696826802313035788346317742030948186480121081009129624182091952422912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogUp - q11EdgeS001G006082P08LogDown) / q11EdgeS001G006082P08LogDown)) + ((q11EdgeS001G006082P08LogK : Rat) * L2.hi))) = N3.frac (318846201485) 1099511627776 := root129_rup_cert (318846201485 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082P08LogPositive.lo = N3.frac (39855774749) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G006082P08LogPositive.hi = N3.frac (318846201485) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318846197992 : Int) * 137438953472 = (39855774749 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogK : Rat) * L2.lo))) = q11EdgeS001G006082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318846201485 : Int) * 1099511627776 = (318846201485 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082P08LogY * q11EdgeS001G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P08LogY) * q11EdgeS001G006082P08LogP6) / ((1 : Rat) - (q11EdgeS001G006082P08LogY ^ 2))))) + ((q11EdgeS001G006082P08LogUp - q11EdgeS001G006082P08LogDown) / q11EdgeS001G006082P08LogDown)) + ((q11EdgeS001G006082P08LogK : Rat) * L2.hi))) = q11EdgeS001G006082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082P08LogValue : QI := ⟨((39855774749 : Rat) / 137438953472), ((318846201485 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P08LogValue_exact : logI q11EdgeS001G006082P08LogArgument = q11EdgeS001G006082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P08LogArgument q11EdgeS001G006082P08LogK q11EdgeS001G006082P08LogPositive q11EdgeS001G006082P08LogValue q11EdgeS001G006082P08LogK_exact q11EdgeS001G006082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08LogArgument = N3.frac (33495439179286266468557188534705849458847121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (33495439179286266468557188534705849458847121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33495439179286266468557188534705849458847120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P08LogPositive.lo = N3.frac (39855774749) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G006082P08LogPositive.hi = N3.frac (318846201485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P08LogValue.lo = N3.frac (39855774749) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G006082P08LogValue.hi = N3.frac (318846201485) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39855774749 : Int) * 137438953472 = (39855774749 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G006082P08LogPositive.lo = q11EdgeS001G006082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318846201485 : Int) * 1099511627776 = (318846201485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P08LogPositive.hi = q11EdgeS001G006082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P08AtanMagnitude : Rat := ((117818106096166258439 : Rat) / 8337512150000000000)
def q11EdgeS001G006082P08AtanReduced : Rat := ((8337512150000000000 : Rat) / 117818106096166258439)
def q11EdgeS001G006082P08AtanRatio : Rat := ((8337512150000000000 : Rat) / 117818106096166258439)
def q11EdgeS001G006082P08AtanDown : Rat := ((38904001513 : Rat) / 549755813888)
def q11EdgeS001G006082P08AtanUp : Rat := ((77808003027 : Rat) / 1099511627776)
def q11EdgeS001G006082P08AtanIndex : Nat := 0
theorem q11EdgeS001G006082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P08AtanArgument = q11EdgeS001G006082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P08AtanArgument = N3.frac (117818106096166258439) (8337512150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8337512150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8337512149999999999 rfl
  have hInt5 : (0 : Int) * 8337512150000000000 ≤ (117818106096166258439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117818106096166258439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P08AtanMagnitude = N3.frac (117818106096166258439) (8337512150000000000) := rfl
  have hInt8 : (8337512150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8337512150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (117818106096166258439 : Int) * 8337512150000000000 = (117818106096166258439 : Int) * 8337512150000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P08AtanArgument = q11EdgeS001G006082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P08AtanMagnitude = q11EdgeS001G006082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P08AtanMagnitude = N3.frac (117818106096166258439) (8337512150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8337512150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8337512149999999999 rfl
  have hInt5 : (1 : Int) * 8337512150000000000 < (117818106096166258439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109480593946166258438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8337512150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8337512150000000000 * (117818106096166258439 : Int) = (8337512150000000000 : Int) * 1 * (117818106096166258439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P08AtanMagnitude) = N3.frac (8337512150000000000) (117818106096166258439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P08AtanReduced = N3.frac (8337512150000000000) (117818106096166258439) := rfl
  have hInt14 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8337512150000000000 : Int) * 117818106096166258439 = (8337512150000000000 : Int) * 117818106096166258439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P08AtanMagnitude) = q11EdgeS001G006082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P08AtanIndex_exact : atIdx q11EdgeS001G006082P08AtanReduced = q11EdgeS001G006082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P08AtanReduced = N3.frac (8337512150000000000) (117818106096166258439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (117818106096166258439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117818106096166258438 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8337512150000000000 : Int) * 8 < (1 : Int) * 117818106096166258439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51118008896166258438 rfl
  have hBridge13 : q11EdgeS001G006082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P08AtanIndex]
theorem q11EdgeS001G006082P08AtanRatio_exact : (q11EdgeS001G006082P08AtanReduced - (q11EdgeS001G006082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P08AtanReduced * ((q11EdgeS001G006082P08AtanIndex : Rat) / 4)) = q11EdgeS001G006082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P08AtanReduced = N3.frac (8337512150000000000) (117818106096166258439) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8337512150000000000 : Int) * 1 - (0 : Int) * 117818106096166258439) * (117818106096166258439 : Int) = (8337512150000000000 : Int) * 117818106096166258439 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P08AtanReduced - ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (8337512150000000000) (117818106096166258439) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8337512150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 117818106096166258439 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P08AtanReduced * ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P08AtanReduced * ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8337512150000000000 : Int) * 1 * (117818106096166258439 : Int) = (8337512150000000000 : Int) * 117818106096166258439 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P08AtanReduced - ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P08AtanReduced * ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8337512150000000000) (117818106096166258439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P08AtanRatio = N3.frac (8337512150000000000) (117818106096166258439) := rfl
  have hInt35 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (117818106096166258439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8337512150000000000 : Int) * 117818106096166258439 = (8337512150000000000 : Int) * 117818106096166258439 := rfl
  have hBridge38 : ((q11EdgeS001G006082P08AtanReduced - ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P08AtanReduced * ((q11EdgeS001G006082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P08AtanDown_exact : rdn q11EdgeS001G006082P08AtanRatio = q11EdgeS001G006082P08AtanDown := by
  have hBridge1 : q11EdgeS001G006082P08AtanRatio = N3.frac (8337512150000000000) (117818106096166258439) := rfl
  have hInt2 : 0 < (117818106096166258439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77808003026 : Int) * 117818106096166258439 ≤ (8337512150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584194779189963586 rfl
  have hInt4 : (8337512150000000000 : Int) * 1099511627776 < ((77808003026 : Int)+1) * 117818106096166258439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117233911316976294852 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P08AtanRatio) = N3.frac (77808003026) 1099511627776 := root129_rdn_cert (77808003026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77808003026 : Int) * 549755813888 = (38904001513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P08AtanRatio) = q11EdgeS001G006082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P08AtanUp_exact : rup q11EdgeS001G006082P08AtanRatio = q11EdgeS001G006082P08AtanUp := by
  have hBridge1 : q11EdgeS001G006082P08AtanRatio = N3.frac (8337512150000000000) (117818106096166258439) := rfl
  have hInt2 : 0 < (117818106096166258439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77808003027 : Int)-1) * 117818106096166258439 < (8337512150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584194779189963585 rfl
  have hInt4 : (8337512150000000000 : Int) * 1099511627776 ≤ (77808003027 : Int) * 117818106096166258439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117233911316976294853 rfl
  have hBridge5 : (rup q11EdgeS001G006082P08AtanRatio) = N3.frac (77808003027) 1099511627776 := root129_rup_cert (77808003027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P08AtanUp = N3.frac (77808003027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77808003027 : Int) * 1099511627776 = (77808003027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P08AtanRatio) = q11EdgeS001G006082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P08AtanH0 : Rat := ((8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G006082P08AtanH1 : Rat := ((9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G006082P08AtanH2 : Rat := ((19063472150171860670039207311578010723447008277896761808904399662605408437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G006082P08AtanH3 : Rat := ((9007963298921741492634630108982804654131750875935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G006082P08AtanH4 : Rat := ((3310924311936718673839463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P08AtanP1 : Rat := ((1513521333723506289169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082P08AtanP2 : Rat := ((2290746827636181295957358035021096646710561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082P08AtanP3 : Rat := ((3467094193786804090775760429763224333030437529388280379512213809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082P08AtanP4 : Rat := ((5247521028325228499626858333381047617938402837548313687793258853917700224261708934721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082P08AtanP5 : Rat := ((7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082P08AtanP6 : Rat := ((12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082P08AtanH6_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 6 0 = q11EdgeS001G006082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P08AtanH5_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 5 1 = q11EdgeS001G006082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1513521333723506289169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH6)) = q11EdgeS001G006082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P08AtanDown ^ 2) 5 0 q11EdgeS001G006082P08AtanH6 q11EdgeS001G006082P08AtanH5 q11EdgeS001G006082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_01b172595cfc8a52 : q11EdgeS001G006082P08AtanH4 = N3.frac (3310924311936718673839463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanH4_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 4 2 = q11EdgeS001G006082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH4 = N3.frac (3310924311936718673839463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_01b172595cfc8a52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1513521333723506289169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1513521333723506289169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH5) = N3.frac (-1513521333723506289169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1513521333723506289169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310924311936718673839463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH5)) = N3.frac (3310924311936718673839463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310924311936718673839463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310924311936718673839463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH5)) = q11EdgeS001G006082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P08AtanDown ^ 2) 4 1 q11EdgeS001G006082P08AtanH5 q11EdgeS001G006082P08AtanH4 q11EdgeS001G006082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aea1cd3a4dfafca7 : q11EdgeS001G006082P08AtanH3 = N3.frac (9007963298921741492634630108982804654131750875935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanH3_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 3 3 = q11EdgeS001G006082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH3 = N3.frac (9007963298921741492634630108982804654131750875935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aea1cd3a4dfafca7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P08AtanH4 = N3.frac (3310924311936718673839463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_01b172595cfc8a52
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1513521333723506289169 : Int) * (3310924311936718673839463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5011154580460044821524256207028075712761676247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH4) = N3.frac (-5011154580460044821524256207028075712761676247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5011154580460044821524256207028075712761676247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9007963298921741492634630108982804654131750875935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH4)) = N3.frac (9007963298921741492634630108982804654131750875935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9007963298921741492634630108982804654131750875935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9007963298921741492634630108982804654131750875935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH4)) = q11EdgeS001G006082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P08AtanDown ^ 2) 3 2 q11EdgeS001G006082P08AtanH4 q11EdgeS001G006082P08AtanH3 q11EdgeS001G006082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d4d1943c32ab2ae0 : q11EdgeS001G006082P08AtanH2 = N3.frac (19063472150171860670039207311578010723447008277896761808904399662605408437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanH2_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 2 4 = q11EdgeS001G006082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH2 = N3.frac (19063472150171860670039207311578010723447008277896761808904399662605408437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d4d1943c32ab2ae0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P08AtanH3 = N3.frac (9007963298921741492634630108982804654131750875935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aea1cd3a4dfafca7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1513521333723506289169 : Int) * (9007963298921741492634630108982804654131750875935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13633744626316429745987187730780766149493158591909944401223497153248015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH3) = N3.frac (-13633744626316429745987187730780766149493158591909944401223497153248015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13633744626316429745987187730780766149493158591909944401223497153248015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19063472150171860670039207311578010723447008277896761808904399662605408437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH3)) = N3.frac (19063472150171860670039207311578010723447008277896761808904399662605408437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19063472150171860670039207311578010723447008277896761808904399662605408437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19063472150171860670039207311578010723447008277896761808904399662605408437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH3)) = q11EdgeS001G006082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P08AtanDown ^ 2) 2 3 q11EdgeS001G006082P08AtanH3 q11EdgeS001G006082P08AtanH2 q11EdgeS001G006082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84c384fde6ee7dd5 : q11EdgeS001G006082P08AtanH1 = N3.frac (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanH1_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 1 5 = q11EdgeS001G006082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH1 = N3.frac (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84c384fde6ee7dd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P08AtanH2 = N3.frac (19063472150171860670039207311578010723447008277896761808904399662605408437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d4d1943c32ab2ae0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1513521333723506289169 : Int) * (19063472150171860670039207311578010723447008277896761808904399662605408437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28852971794129032734455434631467061943377909631804375428952389507353190131947021193563474318853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH2) = N3.frac (-28852971794129032734455434631467061943377909631804375428952389507353190131947021193563474318853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28852971794129032734455434631467061943377909631804375428952389507353190131947021193563474318853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH2)) = N3.frac (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH2)) = q11EdgeS001G006082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P08AtanDown ^ 2) 1 4 q11EdgeS001G006082P08AtanH2 q11EdgeS001G006082P08AtanH1 q11EdgeS001G006082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ac00708a5ed8cb7 : q11EdgeS001G006082P08AtanH0 = N3.frac (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanH0_exact : hsum (-q11EdgeS001G006082P08AtanDown ^ 2) 0 6 = q11EdgeS001G006082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge8 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (-1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P08AtanH0 = N3.frac (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ac00708a5ed8cb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P08AtanH1 = N3.frac (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84c384fde6ee7dd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1513521333723506289169 : Int) * (9608119787927164503071208903750691892611792884594500113980551739534302213292427335355347503852027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14542094275998734419253040729995486150693549195351194694401461649668042411592875765937651229959868728284437988048795563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH1) = N3.frac (-14542094275998734419253040729995486150693549195351194694401461649668042411592875765937651229959868728284437988048795563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14542094275998734419253040729995486150693549195351194694401461649668042411592875765937651229959868728284437988048795563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH1)) = N3.frac (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P08AtanDown ^ 2)) * q11EdgeS001G006082P08AtanH1)) = q11EdgeS001G006082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P08AtanDown ^ 2) 0 5 q11EdgeS001G006082P08AtanH1 q11EdgeS001G006082P08AtanH0 q11EdgeS001G006082P08AtanH1_exact hBridge33
theorem q11EdgeS001G006082P08AtanP0_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0c4674e06ec812e : q11EdgeS001G006082P08AtanP1 = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanP1_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP1 = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0c4674e06ec812e
  have hBridge2 : q11EdgeS001G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge10 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1513521333723506289169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08AtanP0 * (q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1513521333723506289169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1513521333723506289169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P08AtanP0 * (q11EdgeS001G006082P08AtanDown ^ 2)) = q11EdgeS001G006082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08AtanDown ^ 2) 0 q11EdgeS001G006082P08AtanP0 q11EdgeS001G006082P08AtanP1 q11EdgeS001G006082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b9295dfa0ee9c50 : q11EdgeS001G006082P08AtanP2 = N3.frac (2290746827636181295957358035021096646710561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanP2_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP2 = N3.frac (2290746827636181295957358035021096646710561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b9295dfa0ee9c50
  have hBridge2 : q11EdgeS001G006082P08AtanP1 = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0c4674e06ec812e
  have hBridge3 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge10 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1513521333723506289169 : Int) * (1513521333723506289169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2290746827636181295957358035021096646710561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08AtanP1 * (q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (2290746827636181295957358035021096646710561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2290746827636181295957358035021096646710561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2290746827636181295957358035021096646710561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P08AtanP1 * (q11EdgeS001G006082P08AtanDown ^ 2)) = q11EdgeS001G006082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08AtanDown ^ 2) 1 q11EdgeS001G006082P08AtanP1 q11EdgeS001G006082P08AtanP2 q11EdgeS001G006082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf17844cb325399c : q11EdgeS001G006082P08AtanP3 = N3.frac (3467094193786804090775760429763224333030437529388280379512213809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanP3_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP3 = N3.frac (3467094193786804090775760429763224333030437529388280379512213809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf17844cb325399c
  have hBridge2 : q11EdgeS001G006082P08AtanP2 = N3.frac (2290746827636181295957358035021096646710561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b9295dfa0ee9c50
  have hBridge3 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge10 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2290746827636181295957358035021096646710561 : Int) * (1513521333723506289169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3467094193786804090775760429763224333030437529388280379512213809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08AtanP2 * (q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (3467094193786804090775760429763224333030437529388280379512213809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3467094193786804090775760429763224333030437529388280379512213809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3467094193786804090775760429763224333030437529388280379512213809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P08AtanP2 * (q11EdgeS001G006082P08AtanDown ^ 2)) = q11EdgeS001G006082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08AtanDown ^ 2) 2 q11EdgeS001G006082P08AtanP2 q11EdgeS001G006082P08AtanP3 q11EdgeS001G006082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e2b239d0c7e7bb0 : q11EdgeS001G006082P08AtanP4 = N3.frac (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanP4_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP4 = N3.frac (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e2b239d0c7e7bb0
  have hBridge2 : q11EdgeS001G006082P08AtanP3 = N3.frac (3467094193786804090775760429763224333030437529388280379512213809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf17844cb325399c
  have hBridge3 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge10 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3467094193786804090775760429763224333030437529388280379512213809 : Int) * (1513521333723506289169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08AtanP3 * (q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P08AtanP3 * (q11EdgeS001G006082P08AtanDown ^ 2)) = q11EdgeS001G006082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08AtanDown ^ 2) 3 q11EdgeS001G006082P08AtanP3 q11EdgeS001G006082P08AtanP4 q11EdgeS001G006082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e40a2e06c41a656b : q11EdgeS001G006082P08AtanP5 = N3.frac (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanP5_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP5 = N3.frac (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e40a2e06c41a656b
  have hBridge2 : q11EdgeS001G006082P08AtanP4 = N3.frac (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e2b239d0c7e7bb0
  have hBridge3 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge10 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5247521028325228499626858333381047617938402837548313687793258853917700224261708934721 : Int) * (1513521333723506289169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08AtanP4 * (q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P08AtanP4 * (q11EdgeS001G006082P08AtanDown ^ 2)) = q11EdgeS001G006082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08AtanDown ^ 2) 4 q11EdgeS001G006082P08AtanP4 q11EdgeS001G006082P08AtanP5 q11EdgeS001G006082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ccb90f54704ac10 : q11EdgeS001G006082P08AtanP6 = N3.frac (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanP6_exact : (q11EdgeS001G006082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P08AtanP6 = N3.frac (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ccb90f54704ac10
  have hBridge2 : q11EdgeS001G006082P08AtanP5 = N3.frac (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e40a2e06c41a656b
  have hBridge3 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38904001513 : Int) * (38904001513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1513521333723506289169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P08AtanDown ^ 2) = (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanDown) := pow_two q11EdgeS001G006082P08AtanDown
  have hBridge10 : (q11EdgeS001G006082P08AtanDown ^ 2) = N3.frac (1513521333723506289169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7942235025532945062824713637970071361588791817905406899664239343004440241570429794719086037151362770336849 : Int) * (1513521333723506289169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P08AtanP5 * (q11EdgeS001G006082P08AtanDown ^ 2)) = N3.frac (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P08AtanP5 * (q11EdgeS001G006082P08AtanDown ^ 2)) = q11EdgeS001G006082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P08AtanDown ^ 2) 5 q11EdgeS001G006082P08AtanP5 q11EdgeS001G006082P08AtanP6 q11EdgeS001G006082P08AtanP5_exact hBridge19
def q11EdgeS001G006082P08AtanSeries : QI := ⟨((102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Rat) / (3465 * 2 ^ 507)), ((102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G006082P08AtanShifted : QI := ⟨((102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Rat) / (3465 * 2 ^ 507)), ((102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G006082P08AtanPositive : QI := ⟨((41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767 : Rat) / (66089630126953125 * 2 ^ 507)), ((41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS001G006082P08AtanValue : QI := ⟨((1649430317161 : Rat) / 1099511627776), ((1649430317163 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_29e79a8855e092e8 : q11EdgeS001G006082P08AtanSeries.lo = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6e7735ebf5c59f7 : q11EdgeS001G006082P08AtanSeries.hi = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanSeries_exact : atser q11EdgeS001G006082P08AtanRatio = q11EdgeS001G006082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P08AtanRatio q11EdgeS001G006082P08AtanDown q11EdgeS001G006082P08AtanUp q11EdgeS001G006082P08AtanH0 q11EdgeS001G006082P08AtanP6 q11EdgeS001G006082P08AtanSeries
    q11EdgeS001G006082P08AtanDown_exact q11EdgeS001G006082P08AtanUp_exact q11EdgeS001G006082P08AtanH0_exact q11EdgeS001G006082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08AtanDown = N3.frac (38904001513) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082P08AtanUp = N3.frac (77808003027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P08AtanH0 = N3.frac (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ac00708a5ed8cb7
  have hBridge7 : q11EdgeS001G006082P08AtanP6 = N3.frac (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ccb90f54704ac10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38904001513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38904001513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38904001513 : Int) * (8723246799836440975695746891877852311263789431423066258389812083675863217635628549421290033453319023776993385142390720597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (339369206699109307871002533309281013728597010982196379459496498247111465220477541369391862735879743915891833630170560314542848263261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanH0) = N3.frac (339369206699109307871002533309281013728597010982196379459496498247111465220477541369391862735879743915891833630170560314542848263261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38904001513 : Int) * (12020742148590169037933628379643989958609785618800910690962027299092207538448716034954783053228658474445424707037470208130288481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (467654970736134807068695632875249523751111907090436270766964585469430545602318854296788240789394488824785074638513322724793167965950471753 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) = N3.frac (467654970736134807068695632875249523751111907090436270766964585469430545602318854296788240789394488824785074638513322724793167965950471753) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (467654970736134807068695632875249523751111907090436270766964585469430545602318854296788240789394488824785074638513322724793167965950471753 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35973459287394985159130433298096117211623992853110482366689583497648503507870681099752941599184191448060390356808717132676397535842343981 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) / (13 : Rat)) = N3.frac (35973459287394985159130433298096117211623992853110482366689583497648503507870681099752941599184191448060390356808717132676397535842343981) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((339369206699109307871002533309281013728597010982196379459496498247111465220477541369391862735879743915891833630170560314542848263261 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (35973459287394985159130433298096117211623992853110482366689583497648503507870681099752941599184191448060390356808717132676397535842343981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanH0) - ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) / (13 : Rat))) = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((339369206699109307871002533309281013728597010982196379459496498247111465220477541369391862735879743915891833630170560314542848263261 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (35973459287394985159130433298096117211623992853110482366689583497648503507870681099752941599184191448060390356808717132676397535842343981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (102568049090171930153695954142226958891425964449723343938777384455662826107071767894975270869626285101136795501346973767990985071734741886741725041614544149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanH0) + ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) / (13 : Rat))) = N3.frac (102568049090171930153695954142226958891425964449723343938777384455662826107071767894975270869626285101136795501346973767990985071734741886741725041614544149) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77808003027 : Int) * 549755813888 - (38904001513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082P08AtanUp - q11EdgeS001G006082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((102568049090171930153695954142226958891425964449723343938777384455662826107071767894975270869626285101136795501346973767990985071734741886741725041614544149 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanH0) + ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P08AtanUp - q11EdgeS001G006082P08AtanDown)) = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P08AtanSeries.lo = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29e79a8855e092e8
  have hBridge52 : q11EdgeS001G006082P08AtanSeries.hi = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6e7735ebf5c59f7
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanH0) - ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) / (13 : Rat))) = q11EdgeS001G006082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanH0) + ((q11EdgeS001G006082P08AtanDown * q11EdgeS001G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P08AtanUp - q11EdgeS001G006082P08AtanDown)) = q11EdgeS001G006082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_10f3088c77c2880d : q11EdgeS001G006082P08AtanShifted.lo = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04306b72a8017d7b : q11EdgeS001G006082P08AtanShifted.hi = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanShifted_exact : atanS q11EdgeS001G006082P08AtanReduced = q11EdgeS001G006082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P08AtanReduced q11EdgeS001G006082P08AtanRatio q11EdgeS001G006082P08AtanIndex q11EdgeS001G006082P08AtanSeries q11EdgeS001G006082P08AtanShifted
    q11EdgeS001G006082P08AtanIndex_exact q11EdgeS001G006082P08AtanRatio_exact q11EdgeS001G006082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08AtanSeries.lo = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29e79a8855e092e8
  have hBridge5 : q11EdgeS001G006082P08AtanSeries.hi = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6e7735ebf5c59f7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P08AtanSeries.lo) = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P08AtanSeries.hi) = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P08AtanShifted.lo = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10f3088c77c2880d
  have hBridge17 : q11EdgeS001G006082P08AtanShifted.hi = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04306b72a8017d7b
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P08AtanSeries.lo) = q11EdgeS001G006082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P08AtanSeries.hi) = q11EdgeS001G006082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b29301efa3d96b6b : q11EdgeS001G006082P08AtanPositive.lo = N3.frac (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b60cf45bbeb992e5 : q11EdgeS001G006082P08AtanPositive.hi = N3.frac (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P08AtanPositive_exact : atanP q11EdgeS001G006082P08AtanMagnitude = q11EdgeS001G006082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P08AtanMagnitude q11EdgeS001G006082P08AtanReduced q11EdgeS001G006082P08AtanShifted q11EdgeS001G006082P08AtanPositive
    q11EdgeS001G006082P08AtanReduced_exact q11EdgeS001G006082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08AtanMagnitude = N3.frac (117818106096166258439) (8337512150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8337512150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8337512149999999999 rfl
  have hInt7 : (1 : Int) * 8337512150000000000 < (117818106096166258439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109480593946166258438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P08AtanShifted.lo = N3.frac (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10f3088c77c2880d
  have hBridge24 : q11EdgeS001G006082P08AtanShifted.hi = N3.frac (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04306b72a8017d7b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (102568049091492347478750264821149961137670266360052798597509577453432232706815653768389637065148362816849075735730372244106179645505826754384392755065019669 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P08AtanShifted.hi) = N3.frac (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (102568049090171680857623092494979806117523208643631067384506912400020024948258129190845961325806263813251513154900238709485812387325012439306801654170755819 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P08AtanShifted.lo) = N3.frac (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P08AtanPositive.lo = N3.frac (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b29301efa3d96b6b
  have hBridge46 : q11EdgeS001G006082P08AtanPositive.hi = N3.frac (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b60cf45bbeb992e5
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P08AtanShifted.hi) = q11EdgeS001G006082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P08AtanShifted.lo) = q11EdgeS001G006082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P08AtanValue_exact : atanI q11EdgeS001G006082P08AtanArgument = q11EdgeS001G006082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P08AtanArgument q11EdgeS001G006082P08AtanMagnitude q11EdgeS001G006082P08AtanPositive q11EdgeS001G006082P08AtanValue
    q11EdgeS001G006082P08AtanMagnitude_exact q11EdgeS001G006082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08AtanArgument = N3.frac (117818106096166258439) (8337512150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8337512150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8337512149999999999 rfl
  have hInt7 : (0 : Int) * 8337512150000000000 ≤ (117818106096166258439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117818106096166258439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P08AtanPositive.lo = N3.frac (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b29301efa3d96b6b
  have hBridge10 : q11EdgeS001G006082P08AtanPositive.hi = N3.frac (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b60cf45bbeb992e5
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1649430317161 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 474153518306343024658370666294152936248996116139033474332133137233521592890183516513213638881350194539285967145952527226668759627153371329989700341057364784712559624192 rfl
  have hInt13 : (41540839524254484254604701116991425338275558088966046278042040415905190881828622988700793825602791262823117113425558708883011246309839885879070168006283500094282733120767 : Int) * 1099511627776 < ((1649430317161 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27217004822416634464588949400863149462263368848556326622248932757427375879136665440201949617733048986436842842673372780505112963838405434650926676849342635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P08AtanPositive.lo) = N3.frac (1649430317161) 1099511627776 := root129_rdn_cert (1649430317161 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1649430317163 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 479381788118035428191381046689906499258271705720320814664191254048543620210686835952087090063189220002335392464874583196477568928815095456861831890299016168480067026943 rfl
  have hInt17 : (41540839524279673971485237069335187530640981428582947963622452144854114149874347314175221278572325284134051224783668346973491546620014666315540796535077203128398740787969 : Int) * 1099511627776 ≤ (1649430317163 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27211776552604942061055939020467395899254093258975039281916874640612353851816162120763076166551209960973793417354450724535304154536743710524054545300100983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS001G006082P08AtanPositive.hi) = N3.frac (1649430317163) 1099511627776 := root129_rup_cert (1649430317163 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P08AtanValue.lo = N3.frac (1649430317161) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082P08AtanValue.hi = N3.frac (1649430317163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649430317161 : Int) * 1099511627776 = (1649430317161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P08AtanPositive.lo) = q11EdgeS001G006082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649430317163 : Int) * 1099511627776 = (1649430317163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P08AtanPositive.hi) = q11EdgeS001G006082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P08 : EV := ⟨⟨((-949462848343 : Rat) / 1099511627776), ((-118682855791 : Rat) / 137438953472)⟩, ⟨((39855774749 : Rat) / 274877906944), ((318846201485 : Rat) / 2199023255552)⟩, ⟨((1649430317161 : Rat) / 1099511627776), ((1649430317163 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082P08AtU_exact : edge q11EdgeS001G006082P08U q11EdgeS001G006082Y = q11EdgeS001G006082P08 := by
  refine q11Edge082_exact q11EdgeS001G006082P08U q11EdgeS001G006082Y q11EdgeS001G006082P08LogArgument q11EdgeS001G006082P08AtanArgument q11EdgeS001G006082P08LogValue q11EdgeS001G006082P08AtanValue q11EdgeS001G006082P08
    q11EdgeS001G006082P08LogArgument_exact q11EdgeS001G006082P08AtanArgument_exact q11EdgeS001G006082P08LogValue_exact q11EdgeS001G006082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P08U = N3.frac (5773087198712146663511) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (5773087198712146663511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5773087198712146663511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P08LogValue.lo = N3.frac (39855774749) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G006082P08LogValue.hi = N3.frac (318846201485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39855774749 : Int) * (274877906944 : Int) = (39855774749 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) = N3.frac (39855774749) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318846201485 : Int) * (2199023255552 : Int) = (318846201485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) = N3.frac (318846201485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P08AtanValue.lo = N3.frac (1649430317161) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082P08AtanValue.hi = N3.frac (1649430317163) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39855774749 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235022132195 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235022132195) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275227847261527912124688367616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5773087198712146663511 : Int) * (-235022132195 : Int) * (275227847261527912124688367616000 : Int) = (-271360652557797673380782084967329 : Int) * 5006365377294567445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) - (1 : Rat))) = N3.frac (-271360652557797673380782084967329) (275227847261527912124688367616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1649430317161 : Int) * (8600870226922747253896511488 : Int) = (1052898625289845873908359375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.lo) = N3.frac (1052898625289845873908359375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275227847261527912124688367616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275227847261527912124688367616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-271360652557797673380782084967329 : Int) * 8600870226922747253896511488 + (1052898625289845873908359375 : Int) * 275227847261527912124688367616000) * (275227847261527912124688367616000 : Int) = (-237667896548522605415714584967329 : Int) * 275227847261527912124688367616000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.lo)) = N3.frac (-237667896548522605415714584967329) (275227847261527912124688367616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318846201485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880177054067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880177054067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5773087198712146663511 : Int) * (-1880177054067 : Int) * (11009113890461116484987534704640000 : Int) = (-10854426082146513350129755103049237 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10854426082146513350129755103049237) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1649430317163 : Int) * (8600870226922747253896511488 : Int) = (1052898625291122555456328125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.hi) = N3.frac (1052898625291122555456328125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10854426082146513350129755103049237 : Int) * 8600870226922747253896511488 + (1052898625291122555456328125 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-9506715841773876479145655103049237 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.hi)) = N3.frac (-9506715841773876479145655103049237) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275227847261527912124688367616000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-949462848343 : Int) * 275227847261527912124688367616000 ≤ (-237667896548522605415714584967329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78381839539526000274271891357696 rfl
  have hInt80 : (-237667896548522605415714584967329 : Int) * 1099511627776 < ((-949462848343 : Int)+1) * 275227847261527912124688367616000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196846007722001911850416476258303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.lo))) = N3.frac (-949462848343) 1099511627776 := root129_rdn_cert (-949462848343 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-949462846328 : Int)-1) * 11009113890461116484987534704640000 < (-9506715841773876479145655103049237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4661393236489338600615128321753087 rfl
  have hInt84 : (-9506715841773876479145655103049237 : Int) * 1099511627776 ≤ (-949462846328 : Int) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6347720653971777884372406382886912 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.hi))) = N3.frac (-949462846328) 1099511627776 := root129_rup_cert (-949462846328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P08.g.lo = N3.frac (-949462848343) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-949462848343 : Int) * 1099511627776 = (-949462848343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.lo))) = q11EdgeS001G006082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P08.g.hi = N3.frac (-118682855791) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-949462846328 : Int) * 137438953472 = (-118682855791 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P08AtanValue.hi))) = q11EdgeS001G006082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P08.l.lo = N3.frac (39855774749) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39855774749 : Int) * 274877906944 = (39855774749 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.lo) = q11EdgeS001G006082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P08.l.hi = N3.frac (318846201485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318846201485 : Int) * 2199023255552 = (318846201485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P08LogValue.hi) = q11EdgeS001G006082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P08.a.lo = N3.frac (1649430317161) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649430317161 : Int) * 1099511627776 = (1649430317161 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082P08AtanValue.lo = q11EdgeS001G006082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P08.a.hi = N3.frac (1649430317163) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649430317163 : Int) * 1099511627776 = (1649430317163 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082P08AtanValue.hi = q11EdgeS001G006082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P08_exact : edge (q11EdgeS001G006082X - pinnedEdge 8) q11EdgeS001G006082Y = q11EdgeS001G006082P08 := by
  rw [q11EdgeS001G006082P08U_exact]
  exact q11EdgeS001G006082P08AtU_exact

end Li2Lean.P0.Q11Data
end
