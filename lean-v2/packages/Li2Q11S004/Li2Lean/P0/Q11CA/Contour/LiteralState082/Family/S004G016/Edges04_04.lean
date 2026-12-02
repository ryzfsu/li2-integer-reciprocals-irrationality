/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082P04U : Rat := ((14676182825758507 : Rat) / 10781442732152500)
def q11EdgeS004G016082P04LogArgument : Rat := ((277639802603307653939246796931549 : Rat) / 116239507386683963857283256250000)
def q11EdgeS004G016082P04AtanArgument : Rat := ((14676182825758507 : Rat) / 7889832714843750)
theorem q11EdgeS004G016082P04U_exact : q11EdgeS004G016082X - pinnedEdge 4 = q11EdgeS004G016082P04U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (24 : Int) * 5390721366076250) * (10781442732152500 : Int) = (14676182825758507 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 4) = N3.frac (14676182825758507) (10781442732152500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P04U = N3.frac (14676182825758507) (10781442732152500) := rfl
  have hInt9 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14676182825758507 : Int) * 10781442732152500 = (14676182825758507 : Int) * 10781442732152500 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 4) = q11EdgeS004G016082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P04LogArgument_exact : q11EdgeS004G016082P04U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P04LogArgument := by
  have hBridge1 : q11EdgeS004G016082P04U = N3.frac (14676182825758507) (10781442732152500) := rfl
  have hInt2 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676182825758507 : Int) * (14676182825758507 : Int) * (116239507386683963857283256250000 : Int) = (215390342335088955437659882869049 : Int) * 10781442732152500 * 10781442732152500 := rfl
  have hBridge6 : (q11EdgeS004G016082P04U * q11EdgeS004G016082P04U) = N3.frac (215390342335088955437659882869049) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04U ^ 2) = (q11EdgeS004G016082P04U * q11EdgeS004G016082P04U) := pow_two q11EdgeS004G016082P04U
  have hBridge8 : (q11EdgeS004G016082P04U ^ 2) = N3.frac (215390342335088955437659882869049) (116239507386683963857283256250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((215390342335088955437659882869049 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 116239507386683963857283256250000) * (116239507386683963857283256250000 : Int) = (277639802603307653939246796931549 : Int) * 116239507386683963857283256250000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P04U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (277639802603307653939246796931549) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P04LogArgument = N3.frac (277639802603307653939246796931549) (116239507386683963857283256250000) := rfl
  have hInt23 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277639802603307653939246796931549 : Int) * 116239507386683963857283256250000 = (277639802603307653939246796931549 : Int) * 116239507386683963857283256250000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P04U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P04AtanArgument_exact : q11EdgeS004G016082P04U / q11EdgeS004G016082Y = q11EdgeS004G016082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P04U = N3.frac (14676182825758507) (10781442732152500) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676182825758507 : Int) * 8625154185722 * (7889832714843750 : Int) = (14676182825758507 : Int) * 10781442732152500 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P04U / q11EdgeS004G016082Y) = N3.frac (14676182825758507) (7889832714843750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P04AtanArgument = N3.frac (14676182825758507) (7889832714843750) := rfl
  have hInt10 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14676182825758507 : Int) * 7889832714843750 = (14676182825758507 : Int) * 7889832714843750 := rfl
  have hBridge13 : (q11EdgeS004G016082P04U / q11EdgeS004G016082Y) = q11EdgeS004G016082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P04LogK : Int := 1
def q11EdgeS004G016082P04LogDown : Rat := ((656549993541 : Rat) / 549755813888)
def q11EdgeS004G016082P04LogUp : Rat := ((1313099987083 : Rat) / 1099511627776)
def q11EdgeS004G016082P04LogY : Rat := ((106794179653 : Rat) / 1206305807429)
theorem q11EdgeS004G016082P04LogK_exact : logRed q11EdgeS004G016082P04LogArgument = q11EdgeS004G016082P04LogK := by
  have hBridge1 : q11EdgeS004G016082P04LogArgument = N3.frac (277639802603307653939246796931549) (116239507386683963857283256250000) := rfl
  have hInt2 : (116239507386683963857283256250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13587115088755341968494950040949 : Int) * 277639802603307653939246796931549 + (-32453027683964546705873372539696 : Int) * 116239507386683963857283256250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P04LogArgument.num = (277639802603307653939246796931549 : Int) ∧ q11EdgeS004G016082P04LogArgument.den = (116239507386683963857283256250000 : Nat) := N3.canonical hInt2 (13587115088755341968494950040949) (-32453027683964546705873372539696) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 277639802603307653939246796931549 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (277639802603307653939246796931549 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 277639802603307653939246796931549 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 116239507386683963857283256250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (116239507386683963857283256250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 116239507386683963857283256250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (232479014773367927714566512500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277639802603307653939246796931549 : Int) * 1 * (232479014773367927714566512500000 : Int) = (277639802603307653939246796931549 : Int) * 116239507386683963857283256250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P04LogArgument / pow2z (1 : Int)) = N3.frac (277639802603307653939246796931549) (232479014773367927714566512500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (232479014773367927714566512500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232479014773367927714566512499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (277639802603307653939246796931549 : Int) * 3 ≤ (4 : Int) * 232479014773367927714566512500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96996651283548749040525659205353 rfl
  have hBridge42 : (q11EdgeS004G016082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (232479014773367927714566512500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232479014773367927714566512499999 rfl
  have hInt45 : (2 : Int) * 232479014773367927714566512500000 ≤ (277639802603307653939246796931549 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367961378263187106388607365794647 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (107 : Int) - 106 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 277639802603307653939246796931549 : Int) - (Nat.log2 116239507386683963857283256250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G016082P04LogDown_exact : rdn (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK) = q11EdgeS004G016082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogArgument = N3.frac (277639802603307653939246796931549) (116239507386683963857283256250000) := rfl
  have hInt10 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232479014773367927714566512500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277639802603307653939246796931549 : Int) * 1 * (232479014773367927714566512500000 : Int) = (277639802603307653939246796931549 : Int) * 116239507386683963857283256250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK) = N3.frac (277639802603307653939246796931549) (232479014773367927714566512500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (232479014773367927714566512500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1313099987082 : Int) * 232479014773367927714566512500000 ≤ (277639802603307653939246796931549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24607944830546958621771514105024 rfl
  have hInt18 : (277639802603307653939246796931549 : Int) * 1099511627776 < ((1313099987082 : Int)+1) * 232479014773367927714566512500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207871069942820969092794998394975 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK)) = N3.frac (1313099987082) 1099511627776 := root129_rdn_cert (1313099987082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P04LogDown = N3.frac (656549993541) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1313099987082 : Int) * 549755813888 = (656549993541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK)) = q11EdgeS004G016082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P04LogUp_exact : rup (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK) = q11EdgeS004G016082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogArgument = N3.frac (277639802603307653939246796931549) (116239507386683963857283256250000) := rfl
  have hInt10 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232479014773367927714566512500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277639802603307653939246796931549 : Int) * 1 * (232479014773367927714566512500000 : Int) = (277639802603307653939246796931549 : Int) * 116239507386683963857283256250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK) = N3.frac (277639802603307653939246796931549) (232479014773367927714566512500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (232479014773367927714566512500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1313099987083 : Int)-1) * 232479014773367927714566512500000 < (277639802603307653939246796931549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24607944830546958621771514105023 rfl
  have hInt18 : (277639802603307653939246796931549 : Int) * 1099511627776 ≤ (1313099987083 : Int) * 232479014773367927714566512500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207871069942820969092794998394976 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK)) = N3.frac (1313099987083) 1099511627776 := root129_rup_cert (1313099987083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P04LogUp = N3.frac (1313099987083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1313099987083 : Int) * 1099511627776 = (1313099987083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P04LogArgument / pow2z q11EdgeS004G016082P04LogK)) = q11EdgeS004G016082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P04LogY_exact : logCoordinate q11EdgeS004G016082P04LogDown = q11EdgeS004G016082P04LogY := by
  have hBridge1 : q11EdgeS004G016082P04LogDown = N3.frac (656549993541) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((656549993541 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (106794179653 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P04LogDown - (1 : Rat)) = N3.frac (106794179653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((656549993541 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1206305807429 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P04LogDown + (1 : Rat)) = N3.frac (1206305807429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106794179653 : Int) * 549755813888 * (1206305807429 : Int) = (106794179653 : Int) * 549755813888 * (1206305807429 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P04LogDown - (1 : Rat)) / (q11EdgeS004G016082P04LogDown + (1 : Rat))) = N3.frac (106794179653) (1206305807429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P04LogDown = ((q11EdgeS004G016082P04LogDown - (1 : Rat)) / (q11EdgeS004G016082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P04LogDown = N3.frac (106794179653) (1206305807429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt23 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106794179653 : Int) * 1206305807429 = (106794179653 : Int) * 1206305807429 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P04LogDown = q11EdgeS004G016082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P04LogH0 : Rat := ((3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604 : Rat) / 3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495)
def q11EdgeS004G016082P04LogH1 : Rat := ((743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301 : Rat) / 2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695)
def q11EdgeS004G016082P04LogH2 : Rat := ((306774352282584233446970739893677048109670341900695063153181716997723103904 : Rat) / 1525280474034588514997487046471072303826624470699097264415373715332177265895)
def q11EdgeS004G016082P04LogH3 : Rat := ((210921625536709762569622981847336937892485910686335 : Rat) / 1467448636631338246382385202892921468425070034504933)
def q11EdgeS004G016082P04LogH4 : Rat := ((16109555682676063100294132 : Rat) / 144062196402656231527414059)
def q11EdgeS004G016082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P04LogP1 : Rat := ((11404996807757239200409 : Rat) / 1455173701036931631590041)
def q11EdgeS004G016082P04LogP2 : Rat := ((130073952184952816575173167394762061665767281 : Rat) / 2117530500189521279051060898835384514321890381681)
def q11EdgeS004G016082P04LogP3 : Rat := ((1483493009441754642032078818914114392941534474240665733471914017929 : Rat) / 3081374695019370737368660699941560209750756506462822756394694374408438921)
def q11EdgeS004G016082P04LogP4 : Rat := ((16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961 : Rat) / 4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761)
def q11EdgeS004G016082P04LogP5 : Rat := ((192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049 : Rat) / 6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201)
def q11EdgeS004G016082P04LogP6 : Rat := ((2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041 : Rat) / 9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241)
theorem q11EdgeS004G016082P04LogH6_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 6 0 = q11EdgeS004G016082P04LogH6 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P04LogH5_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 5 1 = q11EdgeS004G016082P04LogH5 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11404996807757239200409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1455173701036931631590041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH6)) = q11EdgeS004G016082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 5 0 q11EdgeS004G016082P04LogH6 q11EdgeS004G016082P04LogH5 q11EdgeS004G016082P04LogH6_exact hBridge32
theorem q11EdgeS004G016082P04LogH4_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 4 2 = q11EdgeS004G016082P04LogH4 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH4 = N3.frac (16109555682676063100294132) (144062196402656231527414059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16006910711406247947490451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11404996807757239200409 : Int) * (1 : Int) * (16006910711406247947490451 : Int) = (11404996807757239200409 : Int) * 1455173701036931631590041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH5) = N3.frac (11404996807757239200409) (16006910711406247947490451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16006910711406247947490451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144062196402656231527414059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16006910711406247947490451 + (11404996807757239200409 : Int) * 9) * (144062196402656231527414059 : Int) = (16109555682676063100294132 : Int) * 9 * 16006910711406247947490451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH5)) = N3.frac (16109555682676063100294132) (144062196402656231527414059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144062196402656231527414059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144062196402656231527414059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16109555682676063100294132 : Int) * 144062196402656231527414059 = (16109555682676063100294132 : Int) * 144062196402656231527414059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH5)) = q11EdgeS004G016082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 4 1 q11EdgeS004G016082P04LogH5 q11EdgeS004G016082P04LogH4 q11EdgeS004G016082P04LogH5_exact hBridge32
theorem q11EdgeS004G016082P04LogH3_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 3 3 = q11EdgeS004G016082P04LogH3 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH3 = N3.frac (210921625536709762569622981847336937892485910686335) (1467448636631338246382385202892921468425070034504933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P04LogH4 = N3.frac (16109555682676063100294132) (144062196402656231527414059) := rfl
  have hInt19 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144062196402656231527414059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209635519518762606626055028984703066917867147786419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11404996807757239200409 : Int) * (16109555682676063100294132 : Int) * (209635519518762606626055028984703066917867147786419 : Int) = (183729431135307991938278980376267282088394699988 : Int) * 1455173701036931631590041 * 144062196402656231527414059 := rfl
  have hBridge23 : ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH4) = N3.frac (183729431135307991938278980376267282088394699988) (209635519518762606626055028984703066917867147786419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209635519518762606626055028984703066917867147786419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1467448636631338246382385202892921468425070034504933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209635519518762606626055028984703066917867147786419 + (183729431135307991938278980376267282088394699988 : Int) * 7) * (1467448636631338246382385202892921468425070034504933 : Int) = (210921625536709762569622981847336937892485910686335 : Int) * 7 * 209635519518762606626055028984703066917867147786419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH4)) = N3.frac (210921625536709762569622981847336937892485910686335) (1467448636631338246382385202892921468425070034504933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1467448636631338246382385202892921468425070034504933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1467448636631338246382385202892921468425070034504933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210921625536709762569622981847336937892485910686335 : Int) * 1467448636631338246382385202892921468425070034504933 = (210921625536709762569622981847336937892485910686335 : Int) * 1467448636631338246382385202892921468425070034504933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH4)) = q11EdgeS004G016082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 3 2 q11EdgeS004G016082P04LogH4 q11EdgeS004G016082P04LogH3 q11EdgeS004G016082P04LogH4_exact hBridge32
theorem q11EdgeS004G016082P04LogH2_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 2 4 = q11EdgeS004G016082P04LogH2 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH2 = N3.frac (306774352282584233446970739893677048109670341900695063153181716997723103904) (1525280474034588514997487046471072303826624470699097264415373715332177265895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P04LogH3 = N3.frac (210921625536709762569622981847336937892485910686335) (1467448636631338246382385202892921468425070034504933) := rfl
  have hInt19 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1467448636631338246382385202892921468425070034504933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305056094806917702999497409294214460765324894139819452883074743066435453179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11404996807757239200409 : Int) * (210921625536709762569622981847336937892485910686335 : Int) * (305056094806917702999497409294214460765324894139819452883074743066435453179 : Int) = (343651495133306089494666119892517468869089552175122054021394786257530145 : Int) * 1455173701036931631590041 * 1467448636631338246382385202892921468425070034504933 := rfl
  have hBridge23 : ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH3) = N3.frac (343651495133306089494666119892517468869089552175122054021394786257530145) (305056094806917702999497409294214460765324894139819452883074743066435453179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305056094806917702999497409294214460765324894139819452883074743066435453179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1525280474034588514997487046471072303826624470699097264415373715332177265895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305056094806917702999497409294214460765324894139819452883074743066435453179 + (343651495133306089494666119892517468869089552175122054021394786257530145 : Int) * 5) * (1525280474034588514997487046471072303826624470699097264415373715332177265895 : Int) = (306774352282584233446970739893677048109670341900695063153181716997723103904 : Int) * 5 * 305056094806917702999497409294214460765324894139819452883074743066435453179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH3)) = N3.frac (306774352282584233446970739893677048109670341900695063153181716997723103904) (1525280474034588514997487046471072303826624470699097264415373715332177265895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1525280474034588514997487046471072303826624470699097264415373715332177265895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1525280474034588514997487046471072303826624470699097264415373715332177265895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306774352282584233446970739893677048109670341900695063153181716997723103904 : Int) * 1525280474034588514997487046471072303826624470699097264415373715332177265895 = (306774352282584233446970739893677048109670341900695063153181716997723103904 : Int) * 1525280474034588514997487046471072303826624470699097264415373715332177265895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH3)) = q11EdgeS004G016082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 2 3 q11EdgeS004G016082P04LogH3 q11EdgeS004G016082P04LogH2 q11EdgeS004G016082P04LogH3_exact hBridge32
theorem q11EdgeS004G016082P04LogH1_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 1 5 = q11EdgeS004G016082P04LogH1 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH1 = N3.frac (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301) (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P04LogH2 = N3.frac (306774352282584233446970739893677048109670341900695063153181716997723103904) (1525280474034588514997487046471072303826624470699097264415373715332177265895) := rfl
  have hInt19 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1525280474034588514997487046471072303826624470699097264415373715332177265895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11404996807757239200409 : Int) * (306774352282584233446970739893677048109670341900695063153181716997723103904 : Int) * (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) = (3498760508484667909399696861261388570160282760785467700984164813153258707958882801801850586296736 : Int) * 1455173701036931631590041 * 1525280474034588514997487046471072303826624470699097264415373715332177265895 := rfl
  have hBridge23 : ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH2) = N3.frac (3498760508484667909399696861261388570160282760785467700984164813153258707958882801801850586296736) (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 + (3498760508484667909399696861261388570160282760785467700984164813153258707958882801801850586296736 : Int) * 3) * (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) = (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301 : Int) * 3 * 2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH2)) = N3.frac (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301) (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301 : Int) * 2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 = (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301 : Int) * 2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH2)) = q11EdgeS004G016082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 1 4 q11EdgeS004G016082P04LogH2 q11EdgeS004G016082P04LogH1 q11EdgeS004G016082P04LogH2_exact hBridge32
theorem q11EdgeS004G016082P04LogH0_exact : hsum (q11EdgeS004G016082P04LogY ^ 2) 0 6 = q11EdgeS004G016082P04LogH0 := by
  have hBridge1 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt2 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge6 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge8 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P04LogH0 = N3.frac (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604) (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P04LogH1 = N3.frac (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301) (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695) := rfl
  have hInt19 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11404996807757239200409 : Int) * (743348104681910557215904947383073746337882730177603527623614055531922891433007803793113927549947301 : Int) * (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) = (8477882760949583980121862314152086590362786461513589186004952990959424514681468670149520977828533048681431557619327646109 : Int) * 1455173701036931631590041 * 2219548032520277667919515751565437073303167342250454179767889672156308898175146762973936230890951695 := rfl
  have hBridge23 : ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH1) = N3.frac (8477882760949583980121862314152086590362786461513589186004952990959424514681468670149520977828533048681431557619327646109) (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 + (8477882760949583980121862314152086590362786461513589186004952990959424514681468670149520977828533048681431557619327646109 : Int) * 1) * (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) = (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604 : Int) * 1 * 3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH1)) = N3.frac (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604) (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604 : Int) * 3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 = (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604 : Int) * 3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P04LogY ^ 2) * q11EdgeS004G016082P04LogH1)) = q11EdgeS004G016082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 0 5 q11EdgeS004G016082P04LogH1 q11EdgeS004G016082P04LogH0 q11EdgeS004G016082P04LogH1_exact hBridge32
theorem q11EdgeS004G016082P04LogP0_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P04LogP0 := by
  have hBridge1 : q11EdgeS004G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P04LogP1_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P04LogP1 := by
  have hBridge1 : q11EdgeS004G016082P04LogP1 = N3.frac (11404996807757239200409) (1455173701036931631590041) := rfl
  have hBridge2 : q11EdgeS004G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt4 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge8 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge10 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11404996807757239200409 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1 * 1455173701036931631590041 := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogP0 * (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11404996807757239200409 : Int) * 1455173701036931631590041 = (11404996807757239200409 : Int) * 1455173701036931631590041 := rfl
  have hBridge19 : (q11EdgeS004G016082P04LogP0 * (q11EdgeS004G016082P04LogY ^ 2)) = q11EdgeS004G016082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 0 q11EdgeS004G016082P04LogP0 q11EdgeS004G016082P04LogP1 q11EdgeS004G016082P04LogP0_exact hBridge19
theorem q11EdgeS004G016082P04LogP2_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P04LogP2 := by
  have hBridge1 : q11EdgeS004G016082P04LogP2 = N3.frac (130073952184952816575173167394762061665767281) (2117530500189521279051060898835384514321890381681) := rfl
  have hBridge2 : q11EdgeS004G016082P04LogP1 = N3.frac (11404996807757239200409) (1455173701036931631590041) := rfl
  have hBridge3 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt4 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge8 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge10 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge9.trans hBridge8
  have hInt11 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2117530500189521279051060898835384514321890381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11404996807757239200409 : Int) * (11404996807757239200409 : Int) * (2117530500189521279051060898835384514321890381681 : Int) = (130073952184952816575173167394762061665767281 : Int) * 1455173701036931631590041 * 1455173701036931631590041 := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogP1 * (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (130073952184952816575173167394762061665767281) (2117530500189521279051060898835384514321890381681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2117530500189521279051060898835384514321890381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2117530500189521279051060898835384514321890381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130073952184952816575173167394762061665767281 : Int) * 2117530500189521279051060898835384514321890381681 = (130073952184952816575173167394762061665767281 : Int) * 2117530500189521279051060898835384514321890381681 := rfl
  have hBridge19 : (q11EdgeS004G016082P04LogP1 * (q11EdgeS004G016082P04LogY ^ 2)) = q11EdgeS004G016082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 1 q11EdgeS004G016082P04LogP1 q11EdgeS004G016082P04LogP2 q11EdgeS004G016082P04LogP1_exact hBridge19
theorem q11EdgeS004G016082P04LogP3_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P04LogP3 := by
  have hBridge1 : q11EdgeS004G016082P04LogP3 = N3.frac (1483493009441754642032078818914114392941534474240665733471914017929) (3081374695019370737368660699941560209750756506462822756394694374408438921) := rfl
  have hBridge2 : q11EdgeS004G016082P04LogP2 = N3.frac (130073952184952816575173167394762061665767281) (2117530500189521279051060898835384514321890381681) := rfl
  have hBridge3 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt4 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge8 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge10 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge9.trans hBridge8
  have hInt11 : (2117530500189521279051060898835384514321890381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3081374695019370737368660699941560209750756506462822756394694374408438921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130073952184952816575173167394762061665767281 : Int) * (11404996807757239200409 : Int) * (3081374695019370737368660699941560209750756506462822756394694374408438921 : Int) = (1483493009441754642032078818914114392941534474240665733471914017929 : Int) * 2117530500189521279051060898835384514321890381681 * 1455173701036931631590041 := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogP2 * (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (1483493009441754642032078818914114392941534474240665733471914017929) (3081374695019370737368660699941560209750756506462822756394694374408438921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3081374695019370737368660699941560209750756506462822756394694374408438921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3081374695019370737368660699941560209750756506462822756394694374408438921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1483493009441754642032078818914114392941534474240665733471914017929 : Int) * 3081374695019370737368660699941560209750756506462822756394694374408438921 = (1483493009441754642032078818914114392941534474240665733471914017929 : Int) * 3081374695019370737368660699941560209750756506462822756394694374408438921 := rfl
  have hBridge19 : (q11EdgeS004G016082P04LogP2 * (q11EdgeS004G016082P04LogY ^ 2)) = q11EdgeS004G016082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 2 q11EdgeS004G016082P04LogP2 q11EdgeS004G016082P04LogP3 q11EdgeS004G016082P04LogP2_exact hBridge19
theorem q11EdgeS004G016082P04LogP4_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P04LogP4 := by
  have hBridge1 : q11EdgeS004G016082P04LogP4 = N3.frac (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961) (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761) := rfl
  have hBridge2 : q11EdgeS004G016082P04LogP3 = N3.frac (1483493009441754642032078818914114392941534474240665733471914017929) (3081374695019370737368660699941560209750756506462822756394694374408438921) := rfl
  have hBridge3 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt4 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge8 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge10 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge9.trans hBridge8
  have hInt11 : (3081374695019370737368660699941560209750756506462822756394694374408438921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1483493009441754642032078818914114392941534474240665733471914017929 : Int) * (11404996807757239200409 : Int) * (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 : Int) = (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961 : Int) * 3081374695019370737368660699941560209750756506462822756394694374408438921 * 1455173701036931631590041 := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogP3 * (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961) (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961 : Int) * 4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 = (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961 : Int) * 4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 := rfl
  have hBridge19 : (q11EdgeS004G016082P04LogP3 * (q11EdgeS004G016082P04LogY ^ 2)) = q11EdgeS004G016082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 3 q11EdgeS004G016082P04LogP3 q11EdgeS004G016082P04LogP4 q11EdgeS004G016082P04LogP3_exact hBridge19
theorem q11EdgeS004G016082P04LogP5_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P04LogP5 := by
  have hBridge1 : q11EdgeS004G016082P04LogP5 = N3.frac (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049) (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201) := rfl
  have hBridge2 : q11EdgeS004G016082P04LogP4 = N3.frac (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961) (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761) := rfl
  have hBridge3 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt4 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge8 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge10 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge9.trans hBridge8
  have hInt11 : (4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16919233037013391605135302293878141246493533104950622438561002326104903431098354450132961 : Int) * (11404996807757239200409 : Int) * (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 : Int) = (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049 : Int) * 4483935419232884177615183336495832471319529984344351878318969034659209895303326793886739860385761 * 1455173701036931631590041 := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogP4 * (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049) (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049 : Int) * 6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 = (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049 : Int) * 6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 := rfl
  have hBridge19 : (q11EdgeS004G016082P04LogP4 * (q11EdgeS004G016082P04LogY ^ 2)) = q11EdgeS004G016082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 4 q11EdgeS004G016082P04LogP4 q11EdgeS004G016082P04LogP5 q11EdgeS004G016082P04LogP4_exact hBridge19
theorem q11EdgeS004G016082P04LogP6_exact : (q11EdgeS004G016082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P04LogP6 := by
  have hBridge1 : q11EdgeS004G016082P04LogP6 = N3.frac (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041) (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241) := rfl
  have hBridge2 : q11EdgeS004G016082P04LogP5 = N3.frac (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049) (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201) := rfl
  have hBridge3 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hInt4 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge8 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge10 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge9.trans hBridge8
  have hInt11 : (6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (192963798776838550569290284825157825930628532221288570387832965618748783508709343148339739478909877251375581049 : Int) * (11404996807757239200409 : Int) * (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 : Int) = (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041 : Int) * 6524904899215701700621272609775181532391070109816771032904804000666198528408027527056877381520679499179945316868065806201 * 1455173701036931631590041 := rfl
  have hBridge15 : (q11EdgeS004G016082P04LogP5 * (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041) (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041 : Int) * 9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 = (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041 : Int) * 9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 := rfl
  have hBridge19 : (q11EdgeS004G016082P04LogP5 * (q11EdgeS004G016082P04LogY ^ 2)) = q11EdgeS004G016082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04LogY ^ 2) 5 q11EdgeS004G016082P04LogP5 q11EdgeS004G016082P04LogP6 q11EdgeS004G016082P04LogP5_exact hBridge19
def q11EdgeS004G016082P04LogPositive : QI := ⟨((957313788017 : Rat) / 1099511627776), ((478656894009 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082P04LogPositive_exact : logPos q11EdgeS004G016082P04LogArgument q11EdgeS004G016082P04LogK = q11EdgeS004G016082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P04LogArgument q11EdgeS004G016082P04LogK q11EdgeS004G016082P04LogDown q11EdgeS004G016082P04LogUp q11EdgeS004G016082P04LogY q11EdgeS004G016082P04LogH0 q11EdgeS004G016082P04LogP6 q11EdgeS004G016082P04LogPositive
    q11EdgeS004G016082P04LogDown_exact q11EdgeS004G016082P04LogUp_exact q11EdgeS004G016082P04LogY_exact q11EdgeS004G016082P04LogH0_exact q11EdgeS004G016082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P04LogDown = N3.frac (656549993541) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082P04LogUp = N3.frac (1313099987083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P04LogY = N3.frac (106794179653) (1206305807429) := rfl
  have hBridge7 : q11EdgeS004G016082P04LogH0 = N3.frac (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604) (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495) := rfl
  have hBridge8 : q11EdgeS004G016082P04LogP6 = N3.frac (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041) (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (656549993541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656549993540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1206305807429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206305807428 rfl
  have hInt15 : (0 : Int) * 1206305807429 ≤ (106794179653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106794179653 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G016082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106794179653 : Int) * (3238305807872721925787651804152866945123942490820815250473882933320727696076655094563303824830564885142754363407311901715604 : Int) * (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) = (345832212217312767100678620301710844012571606716358447291030047365544413443503087428111172250177388629408620036970116445621292489405412 : Int) * 1206305807429 * 3229827925111772341807529941838714858533579704359301661287877980329768271561973625893154303852736352094072931849692574069495 := rfl
  have hBridge21 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0) = N3.frac (345832212217312767100678620301710844012571606716358447291030047365544413443503087428111172250177388629408620036970116445621292489405412) (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (345832212217312767100678620301710844012571606716358447291030047365544413443503087428111172250177388629408620036970116445621292489405412 : Int) * (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) = (691664424434625534201357240603421688025143213432716894582060094731088826887006174856222344500354777258817240073940232891242584978810824 : Int) * 1 * 3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) = N3.frac (691664424434625534201357240603421688025143213432716894582060094731088826887006174856222344500354777258817240073940232891242584978810824) (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11453716835180283791720954009731325269226721100658850578838009446217011911536567925906162919546278976488183984735200684726089653463779250956275476188906866389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106794179653 : Int) * (2200751509062553927490920126949021445041494591961830718740879574219304005159356832061058564601415380891589523990418694231892533449041 : Int) * (11453716835180283791720954009731325269226721100658850578838009446217011911536567925906162919546278976488183984735200684726089653463779250956275476188906866389 : Int) = (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * 1206305807429 * 9494870011105720024902939159148028846347265180309186571366118282394165054690374310238226632738144276415242432927342843339441516649483260187644241 := rfl
  have hBridge31 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) = N3.frac (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773) (11453716835180283791720954009731325269226721100658850578838009446217011911536567925906162919546278976488183984735200684726089653463779250956275476188906866389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1206305807429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (106794179653 : Int) * (106794179653 : Int) * (1455173701036931631590041 : Int) = (11404996807757239200409 : Int) * 1206305807429 * 1206305807429 := rfl
  have hBridge36 : (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) = N3.frac (11404996807757239200409) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G016082P04LogY ^ 2) = (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogY) := pow_two q11EdgeS004G016082P04LogY
  have hBridge38 : (q11EdgeS004G016082P04LogY ^ 2) = N3.frac (11404996807757239200409) (1455173701036931631590041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1455173701036931631590041 - (11404996807757239200409 : Int) * 1) * (1455173701036931631590041 : Int) = (1443768704229174392389632 : Int) * 1 * 1455173701036931631590041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2)) = N3.frac (1443768704229174392389632) (1455173701036931631590041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11453716835180283791720954009731325269226721100658850578838009446217011911536567925906162919546278976488183984735200684726089653463779250956275476188906866389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1455173701036931631590041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11363947755482717730009708985854474994057256619163417672111449722954654993190424330313252780762443910991366159062842325901900817666475532423287422270442569728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1443768704229174392389632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * 1455173701036931631590041 * (11363947755482717730009708985854474994057256619163417672111449722954654993190424330313252780762443910991366159062842325901900817666475532423287422270442569728 : Int) = (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * 11453716835180283791720954009731325269226721100658850578838009446217011911536567925906162919546278976488183984735200684726089653463779250956275476188906866389 * (1443768704229174392389632 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))) = N3.frac (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773) (11363947755482717730009708985854474994057256619163417672111449722954654993190424330313252780762443910991366159062842325901900817666475532423287422270442569728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11363947755482717730009708985854474994057256619163417672111449722954654993190424330313252780762443910991366159062842325901900817666475532423287422270442569728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * (5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 : Int) = (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * 1 * 11363947755482717730009708985854474994057256619163417672111449722954654993190424330313252780762443910991366159062842325901900817666475532423287422270442569728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2)))) = N3.frac (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773) (5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G016082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G016082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G016082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1313099987083 : Int) * 549755813888 - (656549993541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G016082P04LogUp - q11EdgeS004G016082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1313099987082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (656549993541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1313099987082 : Int) = (1 : Int) * 1099511627776 * (656549993541 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G016082P04LogUp - q11EdgeS004G016082P04LogDown) / q11EdgeS004G016082P04LogDown) = N3.frac (1) (1313099987082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((691664424434625534201357240603421688025143213432716894582060094731088826887006174856222344500354777258817240073940232891242584978810824 : Int) * 5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 - (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * 3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355) * (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) = (166433908304527389544836821501211930736435901471062128326754764782918063626609635564682646765197381070034491631239481787370983132323051280760212934895201638583 : Int) * 3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 * 5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) = N3.frac (166433908304527389544836821501211930736435901471062128326754764782918063626609635564682646765197381070034491631239481787370983132323051280760212934895201638583) (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G016082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((166433908304527389544836821501211930736435901471062128326754764782918063626609635564682646765197381070034491631239481787370983132323051280760212934895201638583 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560) * (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 : Int) = (77846259776196953489131290195541940449689603994971695623514858611883435148542318515037556201786040501875056347892542094092576463893363977402637309676153947044016756342846727 : Int) * 937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogK : Rat) * L2.lo)) = N3.frac (77846259776196953489131290195541940449689603994971695623514858611883435148542318515037556201786040501875056347892542094092576463893363977402637309676153947044016756342846727) (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((691664424434625534201357240603421688025143213432716894582060094731088826887006174856222344500354777258817240073940232891242584978810824 : Int) * 5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 + (235027452030437241747466059563667362974311039493599679495987607204414499147610792417061638613397860525013834941765527482490406059346196274562773 : Int) * 3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355) * (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) = (166433908304604948604006865790988594536091911700843650969787652677151739536987092349401358326695011410776912925212736352901765756392273114759797179665807353673 : Int) * 3896160183058688279857362579801844336315049376176874501646454719071730894511032333795844283792761530723900683020156691028327554333278355 * 5681973877741358865004854492927237497028628309581708836055724861477327496595212165156626390381221955495683079531421162950950408833237766211643711135221284864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) = N3.frac (166433908304604948604006865790988594536091911700843650969787652677151739536987092349401358326695011410776912925212736352901765756392273114759797179665807353673) (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1313099987082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((166433908304604948604006865790988594536091911700843650969787652677151739536987092349401358326695011410776912925212736352901765756392273114759797179665807353673 : Int) * 1313099987082 + (1 : Int) * 937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560) * (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) = (166433908305318927508165348539176151563294604461801772024648660783650633240358098287322967277515350898333113612828141265504374204254128835525113174084566951753 : Int) * 937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 * 1313099987082 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogUp - q11EdgeS004G016082P04LogDown) / q11EdgeS004G016082P04LogDown)) = N3.frac (166433908305318927508165348539176151563294604461801772024648660783650633240358098287322967277515350898333113612828141265504374204254128835525113174084566951753) (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G016082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((166433908305318927508165348539176151563294604461801772024648660783650633240358098287322967277515350898333113612828141265504374204254128835525113174084566951753 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560) * (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 : Int) = (77846259776272440431829392453059902432377029988135056017506674147601738025176692878439358221788041294907651537559439019140467964371513586649063611312549358019942317516983033 : Int) * 937525689827324212725800991332994187009723671080981957949194602143759036938210007250843354412901622656787708122684491886906817457484231424921212337311512002560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogUp - q11EdgeS004G016082P04LogDown) / q11EdgeS004G016082P04LogDown)) + ((q11EdgeS004G016082P04LogK : Rat) * L2.hi)) = N3.frac (77846259776272440431829392453059902432377029988135056017506674147601738025176692878439358221788041294907651537559439019140467964371513586649063611312549358019942317516983033) (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (957313788017 : Int) * 89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 ≤ (77846259776196953489131290195541940449689603994971695623514858611883435148542318515037556201786040501875056347892542094092576463893363977402637309676153947044016756342846727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3612407141653399132151852021850258461735291901943503026303786405113976967786711155386219899244333534557405980252243239506664624416546775531918785120215287942977537443889152 rfl
  have hInt114 : (77846259776196953489131290195541940449689603994971695623514858611883435148542318515037556201786040501875056347892542094092576463893363977402637309676153947044016756342846727 : Int) * 1099511627776 < ((957313788017 : Int)+1) * 89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85797009994283739685234869716296922764015027682042966046914998131606207066390116013158869289608131394716934470290635091382733707939356032173122369484840712057022462556110847 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogK : Rat) * L2.lo))) = N3.frac (957313788017) 1099511627776 := root129_rdn_cert (957313788017 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((957313788018 : Int)-1) * 89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 < (77846259776272440431829392453059902432377029988135056017506674147601738025176692878439358221788041294907651537559439019140467964371513586649063611312549358019942317516983033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86611178383477449641826565164586343212315126182013293125460451689558249667065810899471022623355949950874699262468493686872023807413070398584609592436625802723853138403524607 rfl
  have hInt118 : (77846259776272440431829392453059902432377029988135056017506674147601738025176692878439358221788041294907651537559439019140467964371513586649063611312549358019942317516983033 : Int) * 1099511627776 ≤ (957313788018 : Int) * 89409417135937138817386721738147181225750319583986469073218784536720184034176827168545089188852464929274340450542878330889398332355902807705041154605056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2798238752459689175560156573560838013435193401973175947758332847161934367111016269074066565496514978399641188074384644017374524942832409120431562168430197276146861596475392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogUp - q11EdgeS004G016082P04LogDown) / q11EdgeS004G016082P04LogDown)) + ((q11EdgeS004G016082P04LogK : Rat) * L2.hi))) = N3.frac (957313788018) 1099511627776 := root129_rup_cert (957313788018 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G016082P04LogPositive.lo = N3.frac (957313788017) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G016082P04LogPositive.hi = N3.frac (478656894009) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (957313788017 : Int) * 1099511627776 = (957313788017 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogK : Rat) * L2.lo))) = q11EdgeS004G016082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (957313788018 : Int) * 549755813888 = (478656894009 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P04LogY * q11EdgeS004G016082P04LogP6) / ((1 : Rat) - (q11EdgeS004G016082P04LogY ^ 2))))) + ((q11EdgeS004G016082P04LogUp - q11EdgeS004G016082P04LogDown) / q11EdgeS004G016082P04LogDown)) + ((q11EdgeS004G016082P04LogK : Rat) * L2.hi))) = q11EdgeS004G016082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G016082P04LogValue : QI := ⟨((957313788017 : Rat) / 1099511627776), ((478656894009 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082P04LogValue_exact : logI q11EdgeS004G016082P04LogArgument = q11EdgeS004G016082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P04LogArgument q11EdgeS004G016082P04LogK q11EdgeS004G016082P04LogPositive q11EdgeS004G016082P04LogValue q11EdgeS004G016082P04LogK_exact q11EdgeS004G016082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P04LogArgument = N3.frac (277639802603307653939246796931549) (116239507386683963857283256250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt7 : (0 : Int) * 116239507386683963857283256250000 < (277639802603307653939246796931549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277639802603307653939246796931548 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P04LogPositive.lo = N3.frac (957313788017) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082P04LogPositive.hi = N3.frac (478656894009) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G016082P04LogValue.lo = N3.frac (957313788017) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082P04LogValue.hi = N3.frac (478656894009) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957313788017 : Int) * 1099511627776 = (957313788017 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082P04LogPositive.lo = q11EdgeS004G016082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (478656894009 : Int) * 549755813888 = (478656894009 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G016082P04LogPositive.hi = q11EdgeS004G016082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P04AtanMagnitude : Rat := ((14676182825758507 : Rat) / 7889832714843750)
def q11EdgeS004G016082P04AtanReduced : Rat := ((7889832714843750 : Rat) / 14676182825758507)
def q11EdgeS004G016082P04AtanRatio : Rat := ((1103482603928993 : Rat) / 37242198366360764)
def q11EdgeS004G016082P04AtanDown : Rat := ((8144604825 : Rat) / 274877906944)
def q11EdgeS004G016082P04AtanUp : Rat := ((32578419301 : Rat) / 1099511627776)
def q11EdgeS004G016082P04AtanIndex : Nat := 2
theorem q11EdgeS004G016082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P04AtanArgument = q11EdgeS004G016082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P04AtanArgument = N3.frac (14676182825758507) (7889832714843750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt5 : (0 : Int) * 7889832714843750 ≤ (14676182825758507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14676182825758507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P04AtanMagnitude = N3.frac (14676182825758507) (7889832714843750) := rfl
  have hInt8 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14676182825758507 : Int) * 7889832714843750 = (14676182825758507 : Int) * 7889832714843750 := rfl
  have hBridge11 : q11EdgeS004G016082P04AtanArgument = q11EdgeS004G016082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P04AtanMagnitude = q11EdgeS004G016082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P04AtanMagnitude = N3.frac (14676182825758507) (7889832714843750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt5 : (1 : Int) * 7889832714843750 < (14676182825758507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6786350110914756 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7889832714843750 * (14676182825758507 : Int) = (7889832714843750 : Int) * 1 * (14676182825758507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P04AtanMagnitude) = N3.frac (7889832714843750) (14676182825758507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P04AtanReduced = N3.frac (7889832714843750) (14676182825758507) := rfl
  have hInt14 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7889832714843750 : Int) * 14676182825758507 = (7889832714843750 : Int) * 14676182825758507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P04AtanMagnitude) = q11EdgeS004G016082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P04AtanIndex_exact : atIdx q11EdgeS004G016082P04AtanReduced = q11EdgeS004G016082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P04AtanReduced = N3.frac (7889832714843750) (14676182825758507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14676182825758507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14676182825758506 rfl
  have hInt12 : (1 : Int) * 14676182825758507 ≤ (7889832714843750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48442478892991493 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (14676182825758507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14676182825758506 rfl
  have hInt24 : (3 : Int) * 14676182825758507 ≤ (7889832714843750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19090113241474479 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (14676182825758507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14676182825758506 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (7889832714843750 : Int) * 8 < (5 : Int) * 14676182825758507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10262252410042534 rfl
  have hBridge37 : q11EdgeS004G016082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G016082P04AtanIndex]
theorem q11EdgeS004G016082P04AtanRatio_exact : (q11EdgeS004G016082P04AtanReduced - (q11EdgeS004G016082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P04AtanReduced * ((q11EdgeS004G016082P04AtanIndex : Rat) / 4)) = q11EdgeS004G016082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P04AtanReduced = N3.frac (7889832714843750) (14676182825758507) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G016082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29352365651517014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7889832714843750 : Int) * 2 - (1 : Int) * 14676182825758507) * (29352365651517014 : Int) = (1103482603928993 : Int) * 14676182825758507 * 2 := rfl
  have hBridge16 : (q11EdgeS004G016082P04AtanReduced - ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1103482603928993) (29352365651517014) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7889832714843750 : Int) * (1 : Int) * (14676182825758507 : Int) = (3944916357421875 : Int) * 14676182825758507 * 2 := rfl
  have hBridge22 : (q11EdgeS004G016082P04AtanReduced * ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (14676182825758507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14676182825758507 + (3944916357421875 : Int) * 1) * (14676182825758507 : Int) = (18621099183180382 : Int) * 1 * 14676182825758507 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P04AtanReduced * ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18621099183180382) (14676182825758507) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29352365651517014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14676182825758507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37242198366360764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18621099183180382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1103482603928993 : Int) * 14676182825758507 * (37242198366360764 : Int) = (1103482603928993 : Int) * 29352365651517014 * (18621099183180382 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P04AtanReduced - ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P04AtanReduced * ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1103482603928993) (37242198366360764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P04AtanRatio = N3.frac (1103482603928993) (37242198366360764) := rfl
  have hInt35 : (37242198366360764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37242198366360764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1103482603928993 : Int) * 37242198366360764 = (1103482603928993 : Int) * 37242198366360764 := rfl
  have hBridge38 : ((q11EdgeS004G016082P04AtanReduced - ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P04AtanReduced * ((q11EdgeS004G016082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P04AtanDown_exact : rdn q11EdgeS004G016082P04AtanRatio = q11EdgeS004G016082P04AtanDown := by
  have hBridge1 : q11EdgeS004G016082P04AtanRatio = N3.frac (1103482603928993) (37242198366360764) := rfl
  have hInt2 : 0 < (37242198366360764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32578419300 : Int) * 37242198366360764 ≤ (1103482603928993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35390201890164368 rfl
  have hInt4 : (1103482603928993 : Int) * 1099511627776 < ((32578419300 : Int)+1) * 37242198366360764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851996476196395 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P04AtanRatio) = N3.frac (32578419300) 1099511627776 := root129_rdn_cert (32578419300 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32578419300 : Int) * 274877906944 = (8144604825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P04AtanRatio) = q11EdgeS004G016082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P04AtanUp_exact : rup q11EdgeS004G016082P04AtanRatio = q11EdgeS004G016082P04AtanUp := by
  have hBridge1 : q11EdgeS004G016082P04AtanRatio = N3.frac (1103482603928993) (37242198366360764) := rfl
  have hInt2 : 0 < (37242198366360764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32578419301 : Int)-1) * 37242198366360764 < (1103482603928993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35390201890164367 rfl
  have hInt4 : (1103482603928993 : Int) * 1099511627776 ≤ (32578419301 : Int) * 37242198366360764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1851996476196396 rfl
  have hBridge5 : (rup q11EdgeS004G016082P04AtanRatio) = N3.frac (32578419301) 1099511627776 := root129_rup_cert (32578419301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P04AtanUp = N3.frac (32578419301) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32578419301 : Int) * 1099511627776 = (32578419301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P04AtanRatio) = q11EdgeS004G016082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P04AtanH0 : Rat := ((27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311 : Rat) / (11 * 2 ^ 380))
def q11EdgeS004G016082P04AtanH1 : Rat := ((358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051 : Rat) / (33 * 2 ^ 304))
def q11EdgeS004G016082P04AtanH2 : Rat := ((4741977115866994491152147676745559647859993059301892944587247777558891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS004G016082P04AtanH3 : Rat := ((62756047983212825413189873706462623149726465831 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G016082P04AtanH4 : Rat := ((830539489695258838084871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G016082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P04AtanP1 : Rat := ((66334587755413280625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G016082P04AtanP2 : Rat := ((4400277532680625539798178294625000390625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G016082P04AtanP3 : Rat := ((291890596139776384706916209922417086728287396098937744140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G016082P04AtanP4 : Rat := ((19362442364613893565421842654162492754348393852499176271217417675781402587890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G016082P04AtanP5 : Rat := ((1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G016082P04AtanP6 : Rat := ((85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G016082P04AtanH6_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 6 0 = q11EdgeS004G016082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P04AtanH5_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 5 1 = q11EdgeS004G016082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-66334587755413280625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH6)) = q11EdgeS004G016082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P04AtanDown ^ 2) 5 0 q11EdgeS004G016082P04AtanH6 q11EdgeS004G016082P04AtanH5 q11EdgeS004G016082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c02307c8b351d528 : q11EdgeS004G016082P04AtanH4 = N3.frac (830539489695258838084871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanH4_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 4 2 = q11EdgeS004G016082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH4 = N3.frac (830539489695258838084871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c02307c8b351d528
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66334587755413280625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-66334587755413280625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH5) = N3.frac (-66334587755413280625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-66334587755413280625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830539489695258838084871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH5)) = N3.frac (830539489695258838084871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830539489695258838084871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830539489695258838084871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH5)) = q11EdgeS004G016082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P04AtanDown ^ 2) 4 1 q11EdgeS004G016082P04AtanH5 q11EdgeS004G016082P04AtanH4 q11EdgeS004G016082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_469fe3226a3430f2 : q11EdgeS004G016082P04AtanH3 = N3.frac (62756047983212825413189873706462623149726465831) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanH3_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 3 3 = q11EdgeS004G016082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH3 = N3.frac (62756047983212825413189873706462623149726465831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_469fe3226a3430f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P04AtanH4 = N3.frac (830539489695258838084871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c02307c8b351d528
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66334587755413280625 : Int) * (830539489695258838084871 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-6121499407058479053529849902166121587769375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH4) = N3.frac (-6121499407058479053529849902166121587769375) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-6121499407058479053529849902166121587769375 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62756047983212825413189873706462623149726465831 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH4)) = N3.frac (62756047983212825413189873706462623149726465831) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62756047983212825413189873706462623149726465831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62756047983212825413189873706462623149726465831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH4)) = q11EdgeS004G016082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P04AtanDown ^ 2) 3 2 q11EdgeS004G016082P04AtanH4 q11EdgeS004G016082P04AtanH3 q11EdgeS004G016082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9cebb853afef8c4f : q11EdgeS004G016082P04AtanH2 = N3.frac (4741977115866994491152147676745559647859993059301892944587247777558891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanH2_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 2 4 = q11EdgeS004G016082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH2 = N3.frac (4741977115866994491152147676745559647859993059301892944587247777558891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9cebb853afef8c4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P04AtanH3 = N3.frac (62756047983212825413189873706462623149726465831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_469fe3226a3430f2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66334587755413280625 : Int) * (62756047983212825413189873706462623149726465831 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-594699510303622541849395713979070140028871813049562417397525260625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH3) = N3.frac (-594699510303622541849395713979070140028871813049562417397525260625) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-594699510303622541849395713979070140028871813049562417397525260625 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4741977115866994491152147676745559647859993059301892944587247777558891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH3)) = N3.frac (4741977115866994491152147676745559647859993059301892944587247777558891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4741977115866994491152147676745559647859993059301892944587247777558891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4741977115866994491152147676745559647859993059301892944587247777558891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH3)) = q11EdgeS004G016082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P04AtanDown ^ 2) 2 3 q11EdgeS004G016082P04AtanH3 q11EdgeS004G016082P04AtanH2 q11EdgeS004G016082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f589623a43f4d9af : q11EdgeS004G016082P04AtanH1 = N3.frac (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanH1_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 1 5 = q11EdgeS004G016082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH1 = N3.frac (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f589623a43f4d9af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P04AtanH2 = N3.frac (4741977115866994491152147676745559647859993059301892944587247777558891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9cebb853afef8c4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66334587755413280625 : Int) * (4741977115866994491152147676745559647859993059301892944587247777558891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-62911419425328143249522984003994523165898662080638938882876417666846216569703820889357375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH2) = N3.frac (-62911419425328143249522984003994523165898662080638938882876417666846216569703820889357375) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-62911419425328143249522984003994523165898662080638938882876417666846216569703820889357375 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH2)) = N3.frac (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH2)) = q11EdgeS004G016082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P04AtanDown ^ 2) 1 4 q11EdgeS004G016082P04AtanH2 q11EdgeS004G016082P04AtanH1 q11EdgeS004G016082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76ed987ad295592f : q11EdgeS004G016082P04AtanH0 = N3.frac (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanH0_exact : hsum (-q11EdgeS004G016082P04AtanDown ^ 2) 0 6 = q11EdgeS004G016082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge8 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (-66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P04AtanH0 = N3.frac (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_76ed987ad295592f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P04AtanH1 = N3.frac (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f589623a43f4d9af
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66334587755413280625 : Int) * (358329597576593566753497872208038572775560741298962863295312089833370570108638148825609866051 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-7923215378602157322606936043942925047922565408136565491212815662386213183454076233961424047666448622317574520625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH1) = N3.frac (-7923215378602157322606936043942925047922565408136565491212815662386213183454076233961424047666448622317574520625) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-7923215378602157322606936043942925047922565408136565491212815662386213183454076233961424047666448622317574520625 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH1)) = N3.frac (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P04AtanDown ^ 2)) * q11EdgeS004G016082P04AtanH1)) = q11EdgeS004G016082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P04AtanDown ^ 2) 0 5 q11EdgeS004G016082P04AtanH1 q11EdgeS004G016082P04AtanH0 q11EdgeS004G016082P04AtanH1_exact hBridge33
theorem q11EdgeS004G016082P04AtanP0_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d53c9b5339797d32 : q11EdgeS004G016082P04AtanP1 = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanP1_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP1 = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d53c9b5339797d32
  have hBridge2 : q11EdgeS004G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge10 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (66334587755413280625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04AtanP0 * (q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66334587755413280625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (66334587755413280625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P04AtanP0 * (q11EdgeS004G016082P04AtanDown ^ 2)) = q11EdgeS004G016082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04AtanDown ^ 2) 0 q11EdgeS004G016082P04AtanP0 q11EdgeS004G016082P04AtanP1 q11EdgeS004G016082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f2c19392b43eaf7 : q11EdgeS004G016082P04AtanP2 = N3.frac (4400277532680625539798178294625000390625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanP2_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP2 = N3.frac (4400277532680625539798178294625000390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f2c19392b43eaf7
  have hBridge2 : q11EdgeS004G016082P04AtanP1 = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d53c9b5339797d32
  have hBridge3 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge10 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66334587755413280625 : Int) * (66334587755413280625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4400277532680625539798178294625000390625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04AtanP1 * (q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (4400277532680625539798178294625000390625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4400277532680625539798178294625000390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4400277532680625539798178294625000390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P04AtanP1 * (q11EdgeS004G016082P04AtanDown ^ 2)) = q11EdgeS004G016082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04AtanDown ^ 2) 1 q11EdgeS004G016082P04AtanP1 q11EdgeS004G016082P04AtanP2 q11EdgeS004G016082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c669dc503ce3fc4 : q11EdgeS004G016082P04AtanP3 = N3.frac (291890596139776384706916209922417086728287396098937744140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanP3_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP3 = N3.frac (291890596139776384706916209922417086728287396098937744140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c669dc503ce3fc4
  have hBridge2 : q11EdgeS004G016082P04AtanP2 = N3.frac (4400277532680625539798178294625000390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f2c19392b43eaf7
  have hBridge3 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge10 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4400277532680625539798178294625000390625 : Int) * (66334587755413280625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (291890596139776384706916209922417086728287396098937744140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04AtanP2 * (q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (291890596139776384706916209922417086728287396098937744140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291890596139776384706916209922417086728287396098937744140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (291890596139776384706916209922417086728287396098937744140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P04AtanP2 * (q11EdgeS004G016082P04AtanDown ^ 2)) = q11EdgeS004G016082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04AtanDown ^ 2) 2 q11EdgeS004G016082P04AtanP2 q11EdgeS004G016082P04AtanP3 q11EdgeS004G016082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54fe0c04558c8c3f : q11EdgeS004G016082P04AtanP4 = N3.frac (19362442364613893565421842654162492754348393852499176271217417675781402587890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanP4_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP4 = N3.frac (19362442364613893565421842654162492754348393852499176271217417675781402587890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54fe0c04558c8c3f
  have hBridge2 : q11EdgeS004G016082P04AtanP3 = N3.frac (291890596139776384706916209922417086728287396098937744140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c669dc503ce3fc4
  have hBridge3 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge10 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291890596139776384706916209922417086728287396098937744140625 : Int) * (66334587755413280625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (19362442364613893565421842654162492754348393852499176271217417675781402587890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04AtanP3 * (q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (19362442364613893565421842654162492754348393852499176271217417675781402587890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19362442364613893565421842654162492754348393852499176271217417675781402587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (19362442364613893565421842654162492754348393852499176271217417675781402587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P04AtanP3 * (q11EdgeS004G016082P04AtanDown ^ 2)) = q11EdgeS004G016082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04AtanDown ^ 2) 3 q11EdgeS004G016082P04AtanP3 q11EdgeS004G016082P04AtanP4 q11EdgeS004G016082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec804ba5db167a78 : q11EdgeS004G016082P04AtanP5 = N3.frac (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanP5_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP5 = N3.frac (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ec804ba5db167a78
  have hBridge2 : q11EdgeS004G016082P04AtanP4 = N3.frac (19362442364613893565421842654162492754348393852499176271217417675781402587890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54fe0c04558c8c3f
  have hBridge3 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge10 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19362442364613893565421842654162492754348393852499176271217417675781402587890625 : Int) * (66334587755413280625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04AtanP4 * (q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P04AtanP4 * (q11EdgeS004G016082P04AtanDown ^ 2)) = q11EdgeS004G016082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04AtanDown ^ 2) 4 q11EdgeS004G016082P04AtanP4 q11EdgeS004G016082P04AtanP5 q11EdgeS004G016082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dafd0eb39e89b1f4 : q11EdgeS004G016082P04AtanP6 = N3.frac (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanP6_exact : (q11EdgeS004G016082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P04AtanP6 = N3.frac (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dafd0eb39e89b1f4
  have hBridge2 : q11EdgeS004G016082P04AtanP5 = N3.frac (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ec804ba5db167a78
  have hBridge3 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8144604825 : Int) * (8144604825 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (66334587755413280625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P04AtanDown ^ 2) = (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanDown) := pow_two q11EdgeS004G016082P04AtanDown
  have hBridge10 : (q11EdgeS004G016082P04AtanDown ^ 2) = N3.frac (66334587755413280625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1284399632194612151689679162952745009163639123708984210107392490879963492051347749829196929931640625 : Int) * (66334587755413280625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P04AtanP5 * (q11EdgeS004G016082P04AtanDown ^ 2)) = N3.frac (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P04AtanP5 * (q11EdgeS004G016082P04AtanDown ^ 2)) = q11EdgeS004G016082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P04AtanDown ^ 2) 5 q11EdgeS004G016082P04AtanP5 q11EdgeS004G016082P04AtanP6 q11EdgeS004G016082P04AtanP5_exact hBridge19
def q11EdgeS004G016082P04AtanSeries : QI := ⟨((216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725 : Rat) / (143 * 2 ^ 494)), ((216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS004G016082P04AtanShifted : QI := ⟨((1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609 : Rat) / (68187713623046875 * 2 ^ 494)), ((344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS004G016082P04AtanPositive : QI := ⟨((751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893 : Rat) / (13637542724609375 * 2 ^ 494)), ((3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS004G016082P04AtanValue : QI := ⟨((1184753998439 : Rat) / 1099511627776), ((1184753998441 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_05c7d6088deca713 : q11EdgeS004G016082P04AtanSeries.lo = N3.frac (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24ee0f351ddb9188 : q11EdgeS004G016082P04AtanSeries.hi = N3.frac (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanSeries_exact : atser q11EdgeS004G016082P04AtanRatio = q11EdgeS004G016082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P04AtanRatio q11EdgeS004G016082P04AtanDown q11EdgeS004G016082P04AtanUp q11EdgeS004G016082P04AtanH0 q11EdgeS004G016082P04AtanP6 q11EdgeS004G016082P04AtanSeries
    q11EdgeS004G016082P04AtanDown_exact q11EdgeS004G016082P04AtanUp_exact q11EdgeS004G016082P04AtanH0_exact q11EdgeS004G016082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P04AtanDown = N3.frac (8144604825) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G016082P04AtanUp = N3.frac (32578419301) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P04AtanH0 = N3.frac (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_76ed987ad295592f
  have hBridge7 : q11EdgeS004G016082P04AtanP6 = N3.frac (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dafd0eb39e89b1f4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8144604825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8144604825 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G016082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (8144604825 : Int) * (27080956044642602301119233132804791565944398183036858018723238899756547504720878219113346626185713054432239168815311 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (220563685266809054102251809073741771171110051123283226972133231882584868132291375021627970153529629889194302769887171504475575 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanH0) = N3.frac (220563685266809054102251809073741771171110051123283226972133231882584868132291375021627970153529629889194302769887171504475575) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8144604825 : Int) * (85200120114834040497191553394366714139018285909677693671599086472973289920427550389038813539868755340635776519775390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) = N3.frac (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) / (13 : Rat)) = N3.frac (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((220563685266809054102251809073741771171110051123283226972133231882584868132291375021627970153529629889194302769887171504475575 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanH0) - ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) / (13 : Rat))) = N3.frac (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((220563685266809054102251809073741771171110051123283226972133231882584868132291375021627970153529629889194302769887171504475575 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (693921309377856880307671724725004267796044052183190458072577885153370489182038092961496147869090394614086664010584354400634765625 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (216649171365575199145591372432248683022592544258601751180577905974743984822092321548505892008555997611559752760862464361320839551771557052594777263475 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanH0) + ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) / (13 : Rat))) = N3.frac (216649171365575199145591372432248683022592544258601751180577905974743984822092321548505892008555997611559752760862464361320839551771557052594777263475) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32578419301 : Int) * 274877906944 - (8144604825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G016082P04AtanUp - q11EdgeS004G016082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((216649171365575199145591372432248683022592544258601751180577905974743984822092321548505892008555997611559752760862464361320839551771557052594777263475 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 494 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187 : Int) * ((143 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanH0) + ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P04AtanUp - q11EdgeS004G016082P04AtanDown)) = N3.frac (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G016082P04AtanSeries.lo = N3.frac (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05c7d6088deca713
  have hBridge52 : q11EdgeS004G016082P04AtanSeries.hi = N3.frac (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24ee0f351ddb9188
  have hInt53 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanH0) - ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) / (13 : Rat))) = q11EdgeS004G016082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanH0) + ((q11EdgeS004G016082P04AtanDown * q11EdgeS004G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P04AtanUp - q11EdgeS004G016082P04AtanDown)) = q11EdgeS004G016082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_285c2095859d06db : q11EdgeS004G016082P04AtanShifted.lo = N3.frac (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_895fe1c380c24aec : q11EdgeS004G016082P04AtanShifted.hi = N3.frac (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanShifted_exact : atanS q11EdgeS004G016082P04AtanReduced = q11EdgeS004G016082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P04AtanReduced q11EdgeS004G016082P04AtanRatio q11EdgeS004G016082P04AtanIndex q11EdgeS004G016082P04AtanSeries q11EdgeS004G016082P04AtanShifted
    q11EdgeS004G016082P04AtanIndex_exact q11EdgeS004G016082P04AtanRatio_exact q11EdgeS004G016082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P04AtanSeries.lo = N3.frac (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05c7d6088deca713
  have hBridge9 : q11EdgeS004G016082P04AtanSeries.hi = N3.frac (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24ee0f351ddb9188
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (216649171365575199130325103625935831655823766314651657289064936826713794744495608075131741246551159566406837507742475679810932943538701255780812419725 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G016082P04AtanSeries.lo) = N3.frac (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (216649171372227227150344766694556094512383561757006276913588240862440183124993532313319709802837298107692116912874562959061387612219265726699858595187 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G016082P04AtanSeries.hi) = N3.frac (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P04AtanShifted.lo = N3.frac (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_285c2095859d06db
  have hBridge21 : q11EdgeS004G016082P04AtanShifted.hi = N3.frac (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_895fe1c380c24aec
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G016082P04AtanSeries.lo) = q11EdgeS004G016082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G016082P04AtanSeries.hi) = q11EdgeS004G016082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2036cb0a10d62bf8 : q11EdgeS004G016082P04AtanPositive.lo = N3.frac (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d93c515018cd8a9 : q11EdgeS004G016082P04AtanPositive.hi = N3.frac (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P04AtanPositive_exact : atanP q11EdgeS004G016082P04AtanMagnitude = q11EdgeS004G016082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P04AtanMagnitude q11EdgeS004G016082P04AtanReduced q11EdgeS004G016082P04AtanShifted q11EdgeS004G016082P04AtanPositive
    q11EdgeS004G016082P04AtanReduced_exact q11EdgeS004G016082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P04AtanMagnitude = N3.frac (14676182825758507) (7889832714843750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt7 : (1 : Int) * 7889832714843750 < (14676182825758507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6786350110914756 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P04AtanShifted.lo = N3.frac (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_285c2095859d06db
  have hBridge24 : q11EdgeS004G016082P04AtanShifted.hi = N3.frac (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_895fe1c380c24aec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) - (344062757743293892229969140006487992457474723214845286537173005889348849843655227632214524496781769874850172534584108592472141452815136783983905719909413657121076483 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P04AtanShifted.hi) = N3.frac (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (1720313788713297527009004385140558875533828562510534441604504515946838729127457898286815645637391366020706348008426610533817393711444266881678969029684362732978042609 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P04AtanShifted.lo) = N3.frac (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P04AtanPositive.lo = N3.frac (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2036cb0a10d62bf8
  have hBridge46 : q11EdgeS004G016082P04AtanPositive.hi = N3.frac (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d93c515018cd8a9
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P04AtanShifted.hi) = q11EdgeS004G016082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P04AtanShifted.lo) = q11EdgeS004G016082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P04AtanValue_exact : atanI q11EdgeS004G016082P04AtanArgument = q11EdgeS004G016082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P04AtanArgument q11EdgeS004G016082P04AtanMagnitude q11EdgeS004G016082P04AtanPositive q11EdgeS004G016082P04AtanValue
    q11EdgeS004G016082P04AtanMagnitude_exact q11EdgeS004G016082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P04AtanArgument = N3.frac (14676182825758507) (7889832714843750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt7 : (0 : Int) * 7889832714843750 ≤ (14676182825758507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14676182825758507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P04AtanPositive.lo = N3.frac (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2036cb0a10d62bf8
  have hBridge10 : q11EdgeS004G016082P04AtanPositive.hi = N3.frac (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d93c515018cd8a9
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1184753998439 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 435562976954799303696769122885933615334933773953899236274562548116901636051332084718845380601207572107187409205542884029671912619876565525527125433895696835404627968 rfl
  have hInt13 : (751592328678506946818227667159707985645201388998550914420947548638841045526270992859011514156912079800704755128511924534600606070048566113393703161135302654869424893 : Int) * 1099511627776 < ((1184753998439 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 261952714756430210502556508145976981105768623547805255245530335049392361841209296026785514302041415198836420716896408273529744445964410722597085766104303164595372031 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P04AtanPositive.lo) = N3.frac (1184753998439) 1099511627776 := root129_rdn_cert (1184753998439 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1184753998441 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2177814915785716466189494454679164024273607650717639498191812072161165331211594253910426044215185788418115953795275004613557126364424490532935941197558625871463448575 rfl
  have hInt17 : (3757961643395706668249417542983201752834535139332244328097115816631653360010175526248471897578391416875709062679634779784196939650935229912789116802185243233177569551 : Int) * 1099511627776 ≤ (1184753998441 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1309763542770431104807133700480388957929904336790882959408652343670304658251112649817728430301059148112003195816921456902451158964780390707685114802441374128536551424 rfl
  have hBridge18 : (rup q11EdgeS004G016082P04AtanPositive.hi) = N3.frac (1184753998441) 1099511627776 := root129_rup_cert (1184753998441 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P04AtanValue.lo = N3.frac (1184753998439) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P04AtanValue.hi = N3.frac (1184753998441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1184753998439 : Int) * 1099511627776 = (1184753998439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P04AtanPositive.lo) = q11EdgeS004G016082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1184753998441 : Int) * 1099511627776 = (1184753998441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P04AtanPositive.hi) = q11EdgeS004G016082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P04 : EV := ⟨⟨((21864724487 : Rat) / 1099511627776), ((10932362245 : Rat) / 549755813888)⟩, ⟨((957313788017 : Rat) / 2199023255552), ((478656894009 : Rat) / 1099511627776)⟩, ⟨((1184753998439 : Rat) / 1099511627776), ((1184753998441 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P04AtU_exact : edge q11EdgeS004G016082P04U q11EdgeS004G016082Y = q11EdgeS004G016082P04 := by
  refine q11Edge082_exact q11EdgeS004G016082P04U q11EdgeS004G016082Y q11EdgeS004G016082P04LogArgument q11EdgeS004G016082P04AtanArgument q11EdgeS004G016082P04LogValue q11EdgeS004G016082P04AtanValue q11EdgeS004G016082P04
    q11EdgeS004G016082P04LogArgument_exact q11EdgeS004G016082P04AtanArgument_exact q11EdgeS004G016082P04LogValue_exact q11EdgeS004G016082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P04U = N3.frac (14676182825758507) (10781442732152500) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (10781442732152500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781442732152499 rfl
  have hInt18 : (0 : Int) * 10781442732152500 ≤ (14676182825758507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14676182825758507 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P04LogValue.lo = N3.frac (957313788017) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082P04LogValue.hi = N3.frac (478656894009) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (957313788017 : Int) * (2199023255552 : Int) = (957313788017 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) = N3.frac (957313788017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (478656894009 : Int) * (1099511627776 : Int) = (478656894009 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) = N3.frac (478656894009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P04AtanValue.lo = N3.frac (1184753998439) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P04AtanValue.hi = N3.frac (1184753998441) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((957313788017 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1241709467535 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1241709467535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4741728659281088018907136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14676182825758507 : Int) * (-1241709467535 : Int) * (4741728659281088018907136000 : Int) = (-3644711032403781481893314049 : Int) * 10781442732152500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) - (1 : Rat))) = N3.frac (-3644711032403781481893314049) (4741728659281088018907136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1184753998439 : Int) * (9483457318562176037814272 : Int) = (7478008684740770655703125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.lo) = N3.frac (7478008684740770655703125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4741728659281088018907136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4741728659281088018907136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3644711032403781481893314049 : Int) * 9483457318562176037814272 + (7478008684740770655703125 : Int) * 4741728659281088018907136000) * (4741728659281088018907136000 : Int) = (94293309966603845958248451 : Int) * 4741728659281088018907136000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.lo)) = N3.frac (94293309966603845958248451) (4741728659281088018907136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((478656894009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-620854733767 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) - (1 : Rat)) = N3.frac (-620854733767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14676182825758507 : Int) * (-620854733767 : Int) * (11854321648202720047267840000 : Int) = (-9111777581002115613320405869 : Int) * 10781442732152500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9111777581002115613320405869) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1184753998441 : Int) * (9483457318562176037814272 : Int) = (7478008684753394388046875 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.hi) = N3.frac (7478008684753394388046875) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9111777581002115613320405869 : Int) * 9483457318562176037814272 + (7478008684753394388046875 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (235733274939627371738187881 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.hi)) = N3.frac (235733274939627371738187881) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4741728659281088018907136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (21864724487 : Int) * 4741728659281088018907136000 ≤ (94293309966603845958248451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2474633845094537414601342976 rfl
  have hInt80 : (94293309966603845958248451 : Int) * 1099511627776 < ((21864724487 : Int)+1) * 4741728659281088018907136000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2267094814186550604305793023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.lo))) = N3.frac (21864724487) 1099511627776 := root129_rdn_cert (21864724487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((21864724490 : Int)-1) * 11854321648202720047267840000 < (235733274939627371738187881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7896183772831236748692422655 rfl
  have hInt84 : (235733274939627371738187881 : Int) * 1099511627776 ≤ (21864724490 : Int) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3958137875371483298575417344 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.hi))) = N3.frac (21864724490) 1099511627776 := root129_rup_cert (21864724490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P04.g.lo = N3.frac (21864724487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21864724487 : Int) * 1099511627776 = (21864724487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.lo))) = q11EdgeS004G016082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P04.g.hi = N3.frac (10932362245) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21864724490 : Int) * 549755813888 = (10932362245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P04AtanValue.hi))) = q11EdgeS004G016082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P04.l.lo = N3.frac (957313788017) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (957313788017 : Int) * 2199023255552 = (957313788017 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.lo) = q11EdgeS004G016082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P04.l.hi = N3.frac (478656894009) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (478656894009 : Int) * 1099511627776 = (478656894009 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P04LogValue.hi) = q11EdgeS004G016082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P04.a.lo = N3.frac (1184753998439) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1184753998439 : Int) * 1099511627776 = (1184753998439 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P04AtanValue.lo = q11EdgeS004G016082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P04.a.hi = N3.frac (1184753998441) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1184753998441 : Int) * 1099511627776 = (1184753998441 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P04AtanValue.hi = q11EdgeS004G016082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P04_exact : edge (q11EdgeS004G016082X - pinnedEdge 4) q11EdgeS004G016082Y = q11EdgeS004G016082P04 := by
  rw [q11EdgeS004G016082P04U_exact]
  exact q11EdgeS004G016082P04AtU_exact

end Li2Lean.P0.Q11Data
end
