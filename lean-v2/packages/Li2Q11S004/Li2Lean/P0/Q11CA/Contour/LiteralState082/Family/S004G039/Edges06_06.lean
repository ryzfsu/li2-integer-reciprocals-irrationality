/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082P06U : Rat := ((4531876845222806217561 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082P06LogArgument : Rat := ((77531890682220544081245599160673839664788721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082P06AtanArgument : Rat := ((4531876845222806217561 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082P06U_exact : q11EdgeS004G039082X - pinnedEdge 6 = q11EdgeS004G039082P06U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (32 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (4531876845222806217561 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 6) = N3.frac (4531876845222806217561) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P06U = N3.frac (4531876845222806217561) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4531876845222806217561 : Int) * 7173642109874103445000 = (4531876845222806217561 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 6) = q11EdgeS004G039082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P06LogArgument_exact : q11EdgeS004G039082P06U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P06LogArgument := by
  have hBridge1 : q11EdgeS004G039082P06U = N3.frac (4531876845222806217561) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4531876845222806217561 : Int) * (4531876845222806217561 : Int) * (51461141120558978443111987842560868025000000 : Int) = (20537907740266614701623099160673839664788721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082P06U * q11EdgeS004G039082P06U) = N3.frac (20537907740266614701623099160673839664788721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06U ^ 2) = (q11EdgeS004G039082P06U * q11EdgeS004G039082P06U) := pow_two q11EdgeS004G039082P06U
  have hBridge8 : (q11EdgeS004G039082P06U ^ 2) = N3.frac (20537907740266614701623099160673839664788721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((20537907740266614701623099160673839664788721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (77531890682220544081245599160673839664788721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P06U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P06LogArgument = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77531890682220544081245599160673839664788721 : Int) * 51461141120558978443111987842560868025000000 = (77531890682220544081245599160673839664788721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P06U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P06AtanArgument_exact : q11EdgeS004G039082P06U / q11EdgeS004G039082Y = q11EdgeS004G039082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P06U = N3.frac (4531876845222806217561) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4531876845222806217561 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (4531876845222806217561 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P06U / q11EdgeS004G039082Y) = N3.frac (4531876845222806217561) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P06AtanArgument = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4531876845222806217561 : Int) * 7549435935350000000000 = (4531876845222806217561 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P06U / q11EdgeS004G039082Y) = q11EdgeS004G039082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P06LogK : Int := 1
def q11EdgeS004G039082P06LogDown : Rat := ((103533478699 : Rat) / 137438953472)
def q11EdgeS004G039082P06LogUp : Rat := ((828267829593 : Rat) / 1099511627776)
def q11EdgeS004G039082P06LogY : Rat := ((-33905474773 : Rat) / 240972432171)
theorem q11EdgeS004G039082P06LogK_exact : logRed q11EdgeS004G039082P06LogArgument = q11EdgeS004G039082P06LogK := by
  have hBridge1 : q11EdgeS004G039082P06LogArgument = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22310373634347333244309789840932593141038319 : Int) * 77531890682220544081245599160673839664788721 + (33613041064234448460849426053989524522448548 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P06LogArgument.num = (77531890682220544081245599160673839664788721 : Int) ∧ q11EdgeS004G039082P06LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (-22310373634347333244309789840932593141038319) (33613041064234448460849426053989524522448548) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 77531890682220544081245599160673839664788721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (77531890682220544081245599160673839664788721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 77531890682220544081245599160673839664788721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77531890682220544081245599160673839664788721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (77531890682220544081245599160673839664788721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P06LogArgument / pow2z (0 : Int)) = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt41 : (4 : Int) * 51461141120558978443111987842560868025000000 < (77531890682220544081245599160673839664788721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26751107564425718471288846111778046894366162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 145 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 77531890682220544081245599160673839664788721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G039082P06LogDown_exact : rdn (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK) = q11EdgeS004G039082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogArgument = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77531890682220544081245599160673839664788721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (77531890682220544081245599160673839664788721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK) = N3.frac (77531890682220544081245599160673839664788721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102922282241117956886223975685121736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (828267829592 : Int) * 102922282241117956886223975685121736050000000 ≤ (77531890682220544081245599160673839664788721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53181795188548301679751290415277626235114496 rfl
  have hInt18 : (77531890682220544081245599160673839664788721 : Int) * 1099511627776 < ((828267829592 : Int)+1) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49740487052569655206472685269844109814885503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK)) = N3.frac (828267829592) 1099511627776 := root129_rdn_cert (828267829592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P06LogDown = N3.frac (103533478699) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (828267829592 : Int) * 137438953472 = (103533478699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK)) = q11EdgeS004G039082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P06LogUp_exact : rup (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK) = q11EdgeS004G039082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogArgument = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77531890682220544081245599160673839664788721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (77531890682220544081245599160673839664788721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK) = N3.frac (77531890682220544081245599160673839664788721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102922282241117956886223975685121736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((828267829593 : Int)-1) * 102922282241117956886223975685121736050000000 < (77531890682220544081245599160673839664788721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53181795188548301679751290415277626235114495 rfl
  have hInt18 : (77531890682220544081245599160673839664788721 : Int) * 1099511627776 ≤ (828267829593 : Int) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49740487052569655206472685269844109814885504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK)) = N3.frac (828267829593) 1099511627776 := root129_rup_cert (828267829593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P06LogUp = N3.frac (828267829593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (828267829593 : Int) * 1099511627776 = (828267829593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P06LogArgument / pow2z q11EdgeS004G039082P06LogK)) = q11EdgeS004G039082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P06LogY_exact : logCoordinate q11EdgeS004G039082P06LogDown = q11EdgeS004G039082P06LogY := by
  have hBridge1 : q11EdgeS004G039082P06LogDown = N3.frac (103533478699) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103533478699 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-33905474773 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P06LogDown - (1 : Rat)) = N3.frac (-33905474773) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103533478699 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240972432171 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P06LogDown + (1 : Rat)) = N3.frac (240972432171) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-33905474773 : Int) * 137438953472 * (240972432171 : Int) = (-33905474773 : Int) * 137438953472 * (240972432171 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P06LogDown - (1 : Rat)) / (q11EdgeS004G039082P06LogDown + (1 : Rat))) = N3.frac (-33905474773) (240972432171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P06LogDown = ((q11EdgeS004G039082P06LogDown - (1 : Rat)) / (q11EdgeS004G039082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P06LogDown = N3.frac (-33905474773) (240972432171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt23 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-33905474773 : Int) * 240972432171 = (-33905474773 : Int) * 240972432171 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P06LogDown = q11EdgeS004G039082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P06LogH0 : Rat := ((85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804 : Rat) / 84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795)
def q11EdgeS004G039082P06LogH1 : Rat := ((492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121 : Rat) / 1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995)
def q11EdgeS004G039082P06LogH2 : Rat := ((5097610837529141766466752235878337595444801743397221775579515726002464 : Rat) / 25127173658378956649686701653579472075227590321525132244368372999020195)
def q11EdgeS004G039082P06LogH3 : Rat := ((12556938931128428269761621322715168876666830765 : Rat) / 86544388719573322358350237044043304954552198079)
def q11EdgeS004G039082P06LogH4 : Rat := ((24040410174323037337756 : Rat) / 212914947910159717835217)
def q11EdgeS004G039082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P06LogP1 : Rat := ((1149581219582539401529 : Rat) / 58067713066407195773241)
def q11EdgeS004G039082P06LogP2 : Rat := ((1321536980416878671989828722035765487537841 : Rat) / 3371859300762596975000658586131557335891644081)
def q11EdgeS004G039082P06LogP3 : Rat := ((1519214093671061873591658752390246570071810287051865803880758889 : Rat) / 195796158376978882984571701196723159027747457050845186319753555836521)
def q11EdgeS004G039082P06LogP4 : Rat := ((1746459990609361562589485507232813155077529622512201134222477337437223459876406941281 : Rat) / 11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561)
def q11EdgeS004G039082P06LogP5 : Rat := ((2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649 : Rat) / 660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201)
def q11EdgeS004G039082P06LogP6 : Rat := ((2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321 : Rat) / 38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441)
theorem q11EdgeS004G039082P06LogH6_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 6 0 = q11EdgeS004G039082P06LogH6 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P06LogH5_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 5 1 = q11EdgeS004G039082P06LogH5 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1149581219582539401529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 58067713066407195773241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH6)) = q11EdgeS004G039082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 5 0 q11EdgeS004G039082P06LogH6 q11EdgeS004G039082P06LogH5 q11EdgeS004G039082P06LogH6_exact hBridge32
theorem q11EdgeS004G039082P06LogH4_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 4 2 = q11EdgeS004G039082P06LogH4 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH4 = N3.frac (24040410174323037337756) (212914947910159717835217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (638744843730479153505651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1149581219582539401529 : Int) * (1 : Int) * (638744843730479153505651 : Int) = (1149581219582539401529 : Int) * 58067713066407195773241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH5) = N3.frac (1149581219582539401529) (638744843730479153505651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (638744843730479153505651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212914947910159717835217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 638744843730479153505651 + (1149581219582539401529 : Int) * 9) * (212914947910159717835217 : Int) = (24040410174323037337756 : Int) * 9 * 638744843730479153505651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH5)) = N3.frac (24040410174323037337756) (212914947910159717835217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212914947910159717835217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212914947910159717835217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24040410174323037337756 : Int) * 212914947910159717835217 = (24040410174323037337756 : Int) * 212914947910159717835217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH5)) = q11EdgeS004G039082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 4 1 q11EdgeS004G039082P06LogH5 q11EdgeS004G039082P06LogH4 q11EdgeS004G039082P06LogH5_exact hBridge32
theorem q11EdgeS004G039082P06LogH3_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 3 3 = q11EdgeS004G039082P06LogH3 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH3 = N3.frac (12556938931128428269761621322715168876666830765) (86544388719573322358350237044043304954552198079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P06LogH4 = N3.frac (24040410174323037337756) (212914947910159717835217) := rfl
  have hInt19 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212914947910159717835217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12363484102796188908335748149149043564936028297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1149581219582539401529 : Int) * (24040410174323037337756 : Int) * (12363484102796188908335748149149043564936028297 : Int) = (27636404047462765917981881938017901675828924 : Int) * 58067713066407195773241 * 212914947910159717835217 := rfl
  have hBridge23 : ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH4) = N3.frac (27636404047462765917981881938017901675828924) (12363484102796188908335748149149043564936028297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12363484102796188908335748149149043564936028297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86544388719573322358350237044043304954552198079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12363484102796188908335748149149043564936028297 + (27636404047462765917981881938017901675828924 : Int) * 7) * (86544388719573322358350237044043304954552198079 : Int) = (12556938931128428269761621322715168876666830765 : Int) * 7 * 12363484102796188908335748149149043564936028297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH4)) = N3.frac (12556938931128428269761621322715168876666830765) (86544388719573322358350237044043304954552198079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86544388719573322358350237044043304954552198079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86544388719573322358350237044043304954552198079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12556938931128428269761621322715168876666830765 : Int) * 86544388719573322358350237044043304954552198079 = (12556938931128428269761621322715168876666830765 : Int) * 86544388719573322358350237044043304954552198079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH4)) = q11EdgeS004G039082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 3 2 q11EdgeS004G039082P06LogH4 q11EdgeS004G039082P06LogH3 q11EdgeS004G039082P06LogH4_exact hBridge32
theorem q11EdgeS004G039082P06LogH2_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 2 4 = q11EdgeS004G039082P06LogH2 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH2 = N3.frac (5097610837529141766466752235878337595444801743397221775579515726002464) (25127173658378956649686701653579472075227590321525132244368372999020195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P06LogH3 = N3.frac (12556938931128428269761621322715168876666830765) (86544388719573322358350237044043304954552198079) := rfl
  have hInt19 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86544388719573322358350237044043304954552198079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5025434731675791329937340330715894415045518064305026448873674599804039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1149581219582539401529 : Int) * (12556938931128428269761621322715168876666830765 : Int) * (5025434731675791329937340330715894415045518064305026448873674599804039 : Int) = (14435221170670087305882381032488636079856735818439065341168225239685 : Int) * 58067713066407195773241 * 86544388719573322358350237044043304954552198079 := rfl
  have hBridge23 : ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH3) = N3.frac (14435221170670087305882381032488636079856735818439065341168225239685) (5025434731675791329937340330715894415045518064305026448873674599804039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5025434731675791329937340330715894415045518064305026448873674599804039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25127173658378956649686701653579472075227590321525132244368372999020195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5025434731675791329937340330715894415045518064305026448873674599804039 + (14435221170670087305882381032488636079856735818439065341168225239685 : Int) * 5) * (25127173658378956649686701653579472075227590321525132244368372999020195 : Int) = (5097610837529141766466752235878337595444801743397221775579515726002464 : Int) * 5 * 5025434731675791329937340330715894415045518064305026448873674599804039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH3)) = N3.frac (5097610837529141766466752235878337595444801743397221775579515726002464) (25127173658378956649686701653579472075227590321525132244368372999020195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25127173658378956649686701653579472075227590321525132244368372999020195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25127173658378956649686701653579472075227590321525132244368372999020195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5097610837529141766466752235878337595444801743397221775579515726002464 : Int) * 25127173658378956649686701653579472075227590321525132244368372999020195 = (5097610837529141766466752235878337595444801743397221775579515726002464 : Int) * 25127173658378956649686701653579472075227590321525132244368372999020195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH3)) = q11EdgeS004G039082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 2 3 q11EdgeS004G039082P06LogH3 q11EdgeS004G039082P06LogH2 q11EdgeS004G039082P06LogH3_exact hBridge32
theorem q11EdgeS004G039082P06LogH1_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 1 5 = q11EdgeS004G039082P06LogH1 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH1 = N3.frac (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121) (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P06LogH2 = N3.frac (5097610837529141766466752235878337595444801743397221775579515726002464) (25127173658378956649686701653579472075227590321525132244368372999020195) := rfl
  have hInt19 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25127173658378956649686701653579472075227590321525132244368372999020195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1149581219582539401529 : Int) * (5097610837529141766466752235878337595444801743397221775579515726002464 : Int) * (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) = (5860117683563920906440633056026534597029853459893739134136717520194960400300735322139367456 : Int) * 58067713066407195773241 * 25127173658378956649686701653579472075227590321525132244368372999020195 := rfl
  have hBridge23 : ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH2) = N3.frac (5860117683563920906440633056026534597029853459893739134136717520194960400300735322139367456) (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 + (5860117683563920906440633056026534597029853459893739134136717520194960400300735322139367456 : Int) * 3) * (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) = (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121 : Int) * 3 * 1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH2)) = N3.frac (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121) (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121 : Int) * 1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 = (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121 : Int) * 1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH2)) = q11EdgeS004G039082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 1 4 q11EdgeS004G039082P06LogH2 q11EdgeS004G039082P06LogH1 q11EdgeS004G039082P06LogH2_exact hBridge32
theorem q11EdgeS004G039082P06LogH0_exact : hsum (q11EdgeS004G039082P06LogY ^ 2) 0 6 = q11EdgeS004G039082P06LogH0 := by
  have hBridge1 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt2 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge6 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge8 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P06LogH0 = N3.frac (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804) (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P06LogH1 = N3.frac (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121) (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995) := rfl
  have hInt19 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1149581219582539401529 : Int) * (492219287738408734350988825205217371774463002754572715212709341434537275003750403468272568121 : Int) * (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) = (565846049100368795255620179550403085868877490138852034168367317007126822993652684902525857951699507271655224057009 : Int) * 58067713066407195773241 * 1459077510164534440333644576447572511532299447884036928235717871743026943810349004438399601995 := rfl
  have hBridge23 : ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH1) = N3.frac (565846049100368795255620179550403085868877490138852034168367317007126822993652684902525857951699507271655224057009) (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 + (565846049100368795255620179550403085868877490138852034168367317007126822993652684902525857951699507271655224057009 : Int) * 1) * (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) = (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804 : Int) * 1 * 84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH1)) = N3.frac (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804) (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804 : Int) * 84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 = (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804 : Int) * 84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P06LogY ^ 2) * q11EdgeS004G039082P06LogH1)) = q11EdgeS004G039082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 0 5 q11EdgeS004G039082P06LogH1 q11EdgeS004G039082P06LogH0 q11EdgeS004G039082P06LogH1_exact hBridge32
theorem q11EdgeS004G039082P06LogP0_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P06LogP0 := by
  have hBridge1 : q11EdgeS004G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P06LogP1_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P06LogP1 := by
  have hBridge1 : q11EdgeS004G039082P06LogP1 = N3.frac (1149581219582539401529) (58067713066407195773241) := rfl
  have hBridge2 : q11EdgeS004G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt4 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge8 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge10 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1149581219582539401529 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 1 * 58067713066407195773241 := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogP0 * (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1149581219582539401529 : Int) * 58067713066407195773241 = (1149581219582539401529 : Int) * 58067713066407195773241 := rfl
  have hBridge19 : (q11EdgeS004G039082P06LogP0 * (q11EdgeS004G039082P06LogY ^ 2)) = q11EdgeS004G039082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 0 q11EdgeS004G039082P06LogP0 q11EdgeS004G039082P06LogP1 q11EdgeS004G039082P06LogP0_exact hBridge19
theorem q11EdgeS004G039082P06LogP2_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P06LogP2 := by
  have hBridge1 : q11EdgeS004G039082P06LogP2 = N3.frac (1321536980416878671989828722035765487537841) (3371859300762596975000658586131557335891644081) := rfl
  have hBridge2 : q11EdgeS004G039082P06LogP1 = N3.frac (1149581219582539401529) (58067713066407195773241) := rfl
  have hBridge3 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt4 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge8 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge10 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge9.trans hBridge8
  have hInt11 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3371859300762596975000658586131557335891644081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1149581219582539401529 : Int) * (1149581219582539401529 : Int) * (3371859300762596975000658586131557335891644081 : Int) = (1321536980416878671989828722035765487537841 : Int) * 58067713066407195773241 * 58067713066407195773241 := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogP1 * (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (1321536980416878671989828722035765487537841) (3371859300762596975000658586131557335891644081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3371859300762596975000658586131557335891644081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3371859300762596975000658586131557335891644081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1321536980416878671989828722035765487537841 : Int) * 3371859300762596975000658586131557335891644081 = (1321536980416878671989828722035765487537841 : Int) * 3371859300762596975000658586131557335891644081 := rfl
  have hBridge19 : (q11EdgeS004G039082P06LogP1 * (q11EdgeS004G039082P06LogY ^ 2)) = q11EdgeS004G039082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 1 q11EdgeS004G039082P06LogP1 q11EdgeS004G039082P06LogP2 q11EdgeS004G039082P06LogP1_exact hBridge19
theorem q11EdgeS004G039082P06LogP3_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P06LogP3 := by
  have hBridge1 : q11EdgeS004G039082P06LogP3 = N3.frac (1519214093671061873591658752390246570071810287051865803880758889) (195796158376978882984571701196723159027747457050845186319753555836521) := rfl
  have hBridge2 : q11EdgeS004G039082P06LogP2 = N3.frac (1321536980416878671989828722035765487537841) (3371859300762596975000658586131557335891644081) := rfl
  have hBridge3 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt4 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge8 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge10 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge9.trans hBridge8
  have hInt11 : (3371859300762596975000658586131557335891644081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195796158376978882984571701196723159027747457050845186319753555836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1321536980416878671989828722035765487537841 : Int) * (1149581219582539401529 : Int) * (195796158376978882984571701196723159027747457050845186319753555836521 : Int) = (1519214093671061873591658752390246570071810287051865803880758889 : Int) * 3371859300762596975000658586131557335891644081 * 58067713066407195773241 := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogP2 * (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (1519214093671061873591658752390246570071810287051865803880758889) (195796158376978882984571701196723159027747457050845186319753555836521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195796158376978882984571701196723159027747457050845186319753555836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195796158376978882984571701196723159027747457050845186319753555836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1519214093671061873591658752390246570071810287051865803880758889 : Int) * 195796158376978882984571701196723159027747457050845186319753555836521 = (1519214093671061873591658752390246570071810287051865803880758889 : Int) * 195796158376978882984571701196723159027747457050845186319753555836521 := rfl
  have hBridge19 : (q11EdgeS004G039082P06LogP2 * (q11EdgeS004G039082P06LogY ^ 2)) = q11EdgeS004G039082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 2 q11EdgeS004G039082P06LogP2 q11EdgeS004G039082P06LogP3 q11EdgeS004G039082P06LogP2_exact hBridge19
theorem q11EdgeS004G039082P06LogP4_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P06LogP4 := by
  have hBridge1 : q11EdgeS004G039082P06LogP4 = N3.frac (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281) (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561) := rfl
  have hBridge2 : q11EdgeS004G039082P06LogP3 = N3.frac (1519214093671061873591658752390246570071810287051865803880758889) (195796158376978882984571701196723159027747457050845186319753555836521) := rfl
  have hBridge3 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt4 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge8 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge10 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge9.trans hBridge8
  have hInt11 : (195796158376978882984571701196723159027747457050845186319753555836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1519214093671061873591658752390246570071810287051865803880758889 : Int) * (1149581219582539401529 : Int) * (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 : Int) = (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281 : Int) * 195796158376978882984571701196723159027747457050845186319753555836521 * 58067713066407195773241 := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogP3 * (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281) (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281 : Int) * 11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 = (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281 : Int) * 11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 := rfl
  have hBridge19 : (q11EdgeS004G039082P06LogP3 * (q11EdgeS004G039082P06LogY ^ 2)) = q11EdgeS004G039082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 3 q11EdgeS004G039082P06LogP3 q11EdgeS004G039082P06LogP4 q11EdgeS004G039082P06LogP3_exact hBridge19
theorem q11EdgeS004G039082P06LogP5_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P06LogP5 := by
  have hBridge1 : q11EdgeS004G039082P06LogP5 = N3.frac (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649) (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201) := rfl
  have hBridge2 : q11EdgeS004G039082P06LogP4 = N3.frac (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281) (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561) := rfl
  have hBridge3 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt4 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge8 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge10 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge9.trans hBridge8
  have hInt11 : (11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1746459990609361562589485507232813155077529622512201134222477337437223459876406941281 : Int) * (1149581219582539401529 : Int) * (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 : Int) = (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649 : Int) * 11369435144139229405197230465825240349602333360135352687551048351244365795924797437182334561 * 58067713066407195773241 := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogP4 * (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649) (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649 : Int) * 660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 = (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649 : Int) * 660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 := rfl
  have hBridge19 : (q11EdgeS004G039082P06LogP4 * (q11EdgeS004G039082P06LogY ^ 2)) = q11EdgeS004G039082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 4 q11EdgeS004G039082P06LogP4 q11EdgeS004G039082P06LogP5 q11EdgeS004G039082P06LogP4_exact hBridge19
theorem q11EdgeS004G039082P06LogP6_exact : (q11EdgeS004G039082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P06LogP6 := by
  have hBridge1 : q11EdgeS004G039082P06LogP6 = N3.frac (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321) (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441) := rfl
  have hBridge2 : q11EdgeS004G039082P06LogP5 = N3.frac (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649) (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201) := rfl
  have hBridge3 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hInt4 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge8 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge10 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge9.trans hBridge8
  have hInt11 : (660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2007697605956820175657285990683185826504684519186128396146685049001394629870563021821714245419695184618649 : Int) * (1149581219582539401529 : Int) * (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 : Int) = (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321 : Int) * 660197097677002710590173801634424746284837212129750298082864390549577813694950977391292213111282829871871953282201 * 58067713066407195773241 := rfl
  have hBridge15 : (q11EdgeS004G039082P06LogP5 * (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321) (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321 : Int) * 38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 = (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321 : Int) * 38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 := rfl
  have hBridge19 : (q11EdgeS004G039082P06LogP5 * (q11EdgeS004G039082P06LogY ^ 2)) = q11EdgeS004G039082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06LogY ^ 2) 5 q11EdgeS004G039082P06LogP5 q11EdgeS004G039082P06LogP6 q11EdgeS004G039082P06LogP5_exact hBridge19
def q11EdgeS004G039082P06LogPositive : QI := ⟨((450648433757 : Rat) / 1099511627776), ((225324216899 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082P06LogPositive_exact : logPos q11EdgeS004G039082P06LogArgument q11EdgeS004G039082P06LogK = q11EdgeS004G039082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P06LogArgument q11EdgeS004G039082P06LogK q11EdgeS004G039082P06LogDown q11EdgeS004G039082P06LogUp q11EdgeS004G039082P06LogY q11EdgeS004G039082P06LogH0 q11EdgeS004G039082P06LogP6 q11EdgeS004G039082P06LogPositive
    q11EdgeS004G039082P06LogDown_exact q11EdgeS004G039082P06LogUp_exact q11EdgeS004G039082P06LogY_exact q11EdgeS004G039082P06LogH0_exact q11EdgeS004G039082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P06LogDown = N3.frac (103533478699) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G039082P06LogUp = N3.frac (828267829593) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P06LogY = N3.frac (-33905474773) (240972432171) := rfl
  have hBridge7 : q11EdgeS004G039082P06LogH0 = N3.frac (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804) (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795) := rfl
  have hBridge8 : q11EdgeS004G039082P06LogP6 = N3.frac (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321) (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103533478699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103533478698 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240972432171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240972432170 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-33905474773 : Int) * 1 < (0 : Int) * 240972432171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33905474772 rfl
  have hBridge16 : q11EdgeS004G039082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082P06LogY) = N3.frac (33905474773) (240972432171) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-33905474773) (240972432171))
  have hInt18 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-33905474773 : Int) * (85291140250982383320994591389301578859089653046790140288135964104202946247179028116785026540566329340828555895272804 : Int) * (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) = (-2891836604140088086157398079619407704095934353123265690164524882129086537256003560228312415235307140598672320825192485974973492 : Int) * 240972432171 * 84725294201882014525738971209751175773220775556651288253967596787195819424185375431882500682614629833556900671215795 := rfl
  have hBridge22 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0) = N3.frac (-2891836604140088086157398079619407704095934353123265690164524882129086537256003560228312415235307140598672320825192485974973492) (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2891836604140088086157398079619407704095934353123265690164524882129086537256003560228312415235307140598672320825192485974973492 : Int) * (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) = (-5783673208280176172314796159238815408191868706246531380329049764258173074512007120456624830470614281197344641650384971949946984 : Int) * 1 * 20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) = N3.frac (-5783673208280176172314796159238815408191868706246531380329049764258173074512007120456624830470614281197344641650384971949946984) (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9237951844047390989892481780659736961568512084788753750933912871805778238573618373982704477632506689009073471266058075664974074531299663731531080411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33905474773 : Int) * (2308011462408785960721189045944467440457756679991552515254459455489940509449180117613282112385537540805979629830481954552514321 : Int) * (9237951844047390989892481780659736961568512084788753750933912871805778238573618373982704477632506689009073471266058075664974074531299663731531080411 : Int) = (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * 240972432171 * 38336135635182998013134502955980196755850886874637394601930723738869948738479998158887423240442530433910385097774928145911152864077383441 := rfl
  have hBridge32 : ((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) = N3.frac (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133) (9237951844047390989892481780659736961568512084788753750933912871805778238573618373982704477632506689009073471266058075664974074531299663731531080411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240972432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-33905474773 : Int) * (-33905474773 : Int) * (58067713066407195773241 : Int) = (1149581219582539401529 : Int) * 240972432171 * 240972432171 := rfl
  have hBridge37 : (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) = N3.frac (1149581219582539401529) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082P06LogY ^ 2) = (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogY) := pow_two q11EdgeS004G039082P06LogY
  have hBridge39 : (q11EdgeS004G039082P06LogY ^ 2) = N3.frac (1149581219582539401529) (58067713066407195773241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 58067713066407195773241 - (1149581219582539401529 : Int) * 1) * (58067713066407195773241 : Int) = (56918131846824656371712 : Int) * 1 * 58067713066407195773241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2)) = N3.frac (56918131846824656371712) (58067713066407195773241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9237951844047390989892481780659736961568512084788753750933912871805778238573618373982704477632506689009073471266058075664974074531299663731531080411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58067713066407195773241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9055065772140618677623127465225004579316299699762994947955230501449735987993165017997854382914108405898474701305369498457055398322365578223552561152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56918131846824656371712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * 58067713066407195773241 * (9055065772140618677623127465225004579316299699762994947955230501449735987993165017997854382914108405898474701305369498457055398322365578223552561152 : Int) = (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * 9237951844047390989892481780659736961568512084788753750933912871805778238573618373982704477632506689009073471266058075664974074531299663731531080411 * (56918131846824656371712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))) = N3.frac (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133) (9055065772140618677623127465225004579316299699762994947955230501449735987993165017997854382914108405898474701305369498457055398322365578223552561152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9055065772140618677623127465225004579316299699762994947955230501449735987993165017997854382914108405898474701305369498457055398322365578223552561152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * (4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 : Int) = (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * 1 * 9055065772140618677623127465225004579316299699762994947955230501449735987993165017997854382914108405898474701305369498457055398322365578223552561152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2)))) = N3.frac (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133) (4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G039082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G039082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((828267829593 : Int) * 137438953472 - (103533478699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G039082P06LogUp - q11EdgeS004G039082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (828267829592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103533478699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (828267829592 : Int) = (1 : Int) * 1099511627776 * (103533478699 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082P06LogUp - q11EdgeS004G039082P06LogDown) / q11EdgeS004G039082P06LogDown) = N3.frac (1) (828267829592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5783673208280176172314796159238815408191868706246531380329049764258173074512007120456624830470614281197344641650384971949946984 : Int) * 4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 - (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * 20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945) * (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) = (-70541973053126502895732150882541939776601984186767235658147898285011966517789910187649806833569500826396489295218349738901518941407797511397597823731 : Int) * 20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 * 4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) = N3.frac (-70541973053126502895732150882541939776601984186767235658147898285011966517789910187649806833569500826396489295218349738901518941407797511397597823731) (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-70541973053126502895732150882541939776601984186767235658147898285011966517789910187649806833569500826396489295218349738901518941407797511397597823731 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680) * (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 : Int) = (9733351990207403397882735917074081965527126193778495647719536266879363256335708466769762565025982079492785636607631122566875763460302262727387750578474922543385981 : Int) * 249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogK : Rat) * L2.lo)) = N3.frac (9733351990207403397882735917074081965527126193778495647719536266879363256335708466769762565025982079492785636607631122566875763460302262727387750578474922543385981) (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5783673208280176172314796159238815408191868706246531380329049764258173074512007120456624830470614281197344641650384971949946984 : Int) * 4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 + (78254224414495930204788844083834078761360348685625817659064772743865494298399944603270309631219993939841600426769284176512006814386724133 : Int) * 20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945) * (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) = (-70541973044518538210137598560015166927380235523017597302729058342514841515964705814825812927209766766962289961835773691956897681991476761815058169101 : Int) * 20416460210231033325848470973493087017799941816033167326678975738434422117489274658189475726583215086499063266663532532741340945 * 4527532886070309338811563732612502289658149849881497473977615250724867993996582508998927191457054202949237350652684749228527699161182789111776280576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) = N3.frac (-70541973044518538210137598560015166927380235523017597302729058342514841515964705814825812927209766766962289961835773691956897681991476761815058169101) (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (828267829592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-70541973044518538210137598560015166927380235523017597302729058342514841515964705814825812927209766766962289961835773691956897681991476761815058169101 : Int) * 828267829592 + (1 : Int) * 249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680) * (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) = (-70541973044217893539612932596339263061267922066022627291401405878105531976236637380876296912509131189303795973427611562134195513086484389520335650061 : Int) * 249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 * 828267829592 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogUp - q11EdgeS004G039082P06LogDown) / q11EdgeS004G039082P06LogDown)) = N3.frac (-70541973044217893539612932596339263061267922066022627291401405878105531976236637380876296912509131189303795973427611562134195513086484389520335650061) (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-70541973044217893539612932596339263061267922066022627291401405878105531976236637380876296912509131189303795973427611562134195513086484389520335650061 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680) * (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 : Int) = (9733351991056994591689215618587042755109254539843854381152085805362975021493602758224399869401647903914442656920977618951451748663779243230930764830552507134407299 : Int) * 249014308733867013634636005293687625931198241743482361068768838789867739669812037994940995530137981162208054285897661207569023453865053401147695431680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogUp - q11EdgeS004G039082P06LogDown) / q11EdgeS004G039082P06LogDown)) + ((q11EdgeS004G039082P06LogK : Rat) * L2.hi)) = N3.frac (9733351991056994591689215618587042755109254539843854381152085805362975021493602758224399869401647903914442656920977618951451748663779243230930764830552507134407299) (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (450648433757 : Int) * 23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 ≤ (9733351990207403397882735917074081965527126193778495647719536266879363256335708466769762565025982079492785636607631122566875763460302262727387750578474922543385981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17210460076380453801330576445756210792458652335576099154196109196388204218037385502603577523410355860361955166384526965680463347817682569999071713273837951968608256 rfl
  have hInt115 : (9733351990207403397882735917074081965527126193778495647719536266879363256335708466769762565025982079492785636607631122566875763460302262727387750578474922543385981 : Int) * 1099511627776 < ((450648433757 : Int)+1) * 23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6537394989334097517280187608893869500357342093390648231665176851534668293808397539821673057390461740098865440409607289496941385255080243678496286726162048031391743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogK : Rat) * L2.lo))) = N3.frac (450648433757) 1099511627776 := root129_rdn_cert (450648433757 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((450648433798 : Int)-1) * 23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 < (9733351991056994591689215618587042755109254539843854381152085805362975021493602758224399869401647903914442656920977618951451748663779243230930764830552507134407299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1431653894115987203718141974461159700692101058706418679618193887854297798032493203374652305046776033834634712330797149218139433303165758431743936790022540465537023 rfl
  have hInt119 : (9733351991056994591689215618587042755109254539843854381152085805362975021493602758224399869401647903914442656920977618951451748663779243230930764830552507134407299 : Int) * 1099511627776 ≤ (450648433798 : Int) * 23747855065714551318610764054650080292815994428966747385861286047922872511845783042425250580800817600460820606794134255177404733072762813677568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22316201171598564114892622080188920592123893370260328706243092160068574713813289839050598275754041566626185894463337105959265299769597055245824063209977459534462976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogUp - q11EdgeS004G039082P06LogDown) / q11EdgeS004G039082P06LogDown)) + ((q11EdgeS004G039082P06LogK : Rat) * L2.hi))) = N3.frac (450648433798) 1099511627776 := root129_rup_cert (450648433798 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082P06LogPositive.lo = N3.frac (450648433757) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082P06LogPositive.hi = N3.frac (225324216899) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (450648433757 : Int) * 1099511627776 = (450648433757 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogK : Rat) * L2.lo))) = q11EdgeS004G039082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (450648433798 : Int) * 549755813888 = (225324216899 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082P06LogY * q11EdgeS004G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P06LogY) * q11EdgeS004G039082P06LogP6) / ((1 : Rat) - (q11EdgeS004G039082P06LogY ^ 2))))) + ((q11EdgeS004G039082P06LogUp - q11EdgeS004G039082P06LogDown) / q11EdgeS004G039082P06LogDown)) + ((q11EdgeS004G039082P06LogK : Rat) * L2.hi))) = q11EdgeS004G039082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082P06LogValue : QI := ⟨((450648433757 : Rat) / 1099511627776), ((225324216899 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082P06LogValue_exact : logI q11EdgeS004G039082P06LogArgument = q11EdgeS004G039082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P06LogArgument q11EdgeS004G039082P06LogK q11EdgeS004G039082P06LogPositive q11EdgeS004G039082P06LogValue q11EdgeS004G039082P06LogK_exact q11EdgeS004G039082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P06LogArgument = N3.frac (77531890682220544081245599160673839664788721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (77531890682220544081245599160673839664788721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77531890682220544081245599160673839664788720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P06LogPositive.lo = N3.frac (450648433757) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082P06LogPositive.hi = N3.frac (225324216899) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G039082P06LogValue.lo = N3.frac (450648433757) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082P06LogValue.hi = N3.frac (225324216899) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (450648433757 : Int) * 1099511627776 = (450648433757 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082P06LogPositive.lo = q11EdgeS004G039082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (225324216899 : Int) * 549755813888 = (225324216899 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G039082P06LogPositive.hi = q11EdgeS004G039082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P06AtanMagnitude : Rat := ((4531876845222806217561 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P06AtanReduced : Rat := ((4531876845222806217561 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P06AtanRatio : Rat := ((1514317755095612435122 : Rat) / 19630748715922806217561)
def q11EdgeS004G039082P06AtanDown : Rat := ((10602053467 : Rat) / 137438953472)
def q11EdgeS004G039082P06AtanUp : Rat := ((84816427737 : Rat) / 1099511627776)
def q11EdgeS004G039082P06AtanIndex : Nat := 2
theorem q11EdgeS004G039082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P06AtanArgument = q11EdgeS004G039082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P06AtanArgument = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (4531876845222806217561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4531876845222806217561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P06AtanMagnitude = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4531876845222806217561 : Int) * 7549435935350000000000 = (4531876845222806217561 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P06AtanArgument = q11EdgeS004G039082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P06AtanMagnitude = q11EdgeS004G039082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P06AtanMagnitude = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (4531876845222806217561 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3017559090127193782439 rfl
  have hBridge6 : q11EdgeS004G039082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P06AtanReduced = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4531876845222806217561 : Int) * 7549435935350000000000 = (4531876845222806217561 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P06AtanMagnitude = q11EdgeS004G039082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P06AtanIndex_exact : atIdx q11EdgeS004G039082P06AtanReduced = q11EdgeS004G039082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P06AtanReduced = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt12 : (1 : Int) * 7549435935350000000000 ≤ (4531876845222806217561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28705578826432449740488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt24 : (3 : Int) * 7549435935350000000000 ≤ (4531876845222806217561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13606706955732449740488 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4531876845222806217561 : Int) * 8 < (5 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492164914967550259511 rfl
  have hBridge37 : q11EdgeS004G039082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G039082P06AtanIndex]
theorem q11EdgeS004G039082P06AtanRatio_exact : (q11EdgeS004G039082P06AtanReduced - (q11EdgeS004G039082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P06AtanReduced * ((q11EdgeS004G039082P06AtanIndex : Rat) / 4)) = q11EdgeS004G039082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P06AtanReduced = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G039082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G039082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4531876845222806217561 : Int) * 2 - (1 : Int) * 7549435935350000000000) * (7549435935350000000000 : Int) = (757158877547806217561 : Int) * 7549435935350000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G039082P06AtanReduced - ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (757158877547806217561) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4531876845222806217561 : Int) * (1 : Int) * (15098871870700000000000 : Int) = (4531876845222806217561 : Int) * 7549435935350000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G039082P06AtanReduced * ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4531876845222806217561) (15098871870700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15098871870700000000000 + (4531876845222806217561 : Int) * 1) * (15098871870700000000000 : Int) = (19630748715922806217561 : Int) * 1 * 15098871870700000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P06AtanReduced * ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19630748715922806217561) (15098871870700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19630748715922806217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19630748715922806217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (757158877547806217561 : Int) * 15098871870700000000000 * (19630748715922806217561 : Int) = (1514317755095612435122 : Int) * 7549435935350000000000 * (19630748715922806217561 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P06AtanReduced - ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P06AtanReduced * ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1514317755095612435122) (19630748715922806217561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P06AtanRatio = N3.frac (1514317755095612435122) (19630748715922806217561) := rfl
  have hInt35 : (19630748715922806217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19630748715922806217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1514317755095612435122 : Int) * 19630748715922806217561 = (1514317755095612435122 : Int) * 19630748715922806217561 := rfl
  have hBridge38 : ((q11EdgeS004G039082P06AtanReduced - ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P06AtanReduced * ((q11EdgeS004G039082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P06AtanDown_exact : rdn q11EdgeS004G039082P06AtanRatio = q11EdgeS004G039082P06AtanDown := by
  have hBridge1 : q11EdgeS004G039082P06AtanRatio = N3.frac (1514317755095612435122) (19630748715922806217561) := rfl
  have hInt2 : 0 < (19630748715922806217561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84816427736 : Int) * 19630748715922806217561 ≤ (1514317755095612435122 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7633460950523362476776 rfl
  have hInt4 : (1514317755095612435122 : Int) * 1099511627776 < ((84816427736 : Int)+1) * 19630748715922806217561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11997287765399443740784 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P06AtanRatio) = N3.frac (84816427736) 1099511627776 := root129_rdn_cert (84816427736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84816427736 : Int) * 137438953472 = (10602053467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P06AtanRatio) = q11EdgeS004G039082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P06AtanUp_exact : rup q11EdgeS004G039082P06AtanRatio = q11EdgeS004G039082P06AtanUp := by
  have hBridge1 : q11EdgeS004G039082P06AtanRatio = N3.frac (1514317755095612435122) (19630748715922806217561) := rfl
  have hInt2 : 0 < (19630748715922806217561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84816427737 : Int)-1) * 19630748715922806217561 < (1514317755095612435122 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7633460950523362476775 rfl
  have hInt4 : (1514317755095612435122 : Int) * 1099511627776 ≤ (84816427737 : Int) * 19630748715922806217561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11997287765399443740785 rfl
  have hBridge5 : (rup q11EdgeS004G039082P06AtanRatio) = N3.frac (84816427737) 1099511627776 := root129_rup_cert (84816427737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P06AtanUp = N3.frac (84816427737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84816427737 : Int) * 1099511627776 = (84816427737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P06AtanRatio) = q11EdgeS004G039082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P06AtanH0 : Rat := ((8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G039082P06AtanH1 : Rat := ((146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G039082P06AtanH2 : Rat := ((4651049270211350809520032197216696901420340306067633211737515712045997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G039082P06AtanH3 : Rat := ((35161686676141889933115782872365071589520763215 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G039082P06AtanH4 : Rat := ((206772493406810248921823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G039082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P06AtanP1 : Rat := ((112403537717126720089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G039082P06AtanP2 : Rat := ((12634555291325529144695842251606956167921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G039082P06AtanP3 : Rat := ((1420168712227632090111794047002772652488527502854975048064969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G039082P06AtanP4 : Rat := ((159631987409561926636089085835530449209156196610721125272905361050119345149462241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G039082P06AtanP5 : Rat := ((17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G039082P06AtanP6 : Rat := ((2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G039082P06AtanH6_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 6 0 = q11EdgeS004G039082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P06AtanH5_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 5 1 = q11EdgeS004G039082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-112403537717126720089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH6)) = q11EdgeS004G039082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P06AtanDown ^ 2) 5 0 q11EdgeS004G039082P06AtanH6 q11EdgeS004G039082P06AtanH5 q11EdgeS004G039082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_550750c5c8cd642b : q11EdgeS004G039082P06AtanH4 = N3.frac (206772493406810248921823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanH4_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 4 2 = q11EdgeS004G039082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH4 = N3.frac (206772493406810248921823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_550750c5c8cd642b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-112403537717126720089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-112403537717126720089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH5) = N3.frac (-112403537717126720089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-112403537717126720089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206772493406810248921823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH5)) = N3.frac (206772493406810248921823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206772493406810248921823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206772493406810248921823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH5)) = q11EdgeS004G039082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P06AtanDown ^ 2) 4 1 q11EdgeS004G039082P06AtanH5 q11EdgeS004G039082P06AtanH4 q11EdgeS004G039082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_de898f9ca462485d : q11EdgeS004G039082P06AtanH3 = N3.frac (35161686676141889933115782872365071589520763215) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanH3_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 3 3 = q11EdgeS004G039082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH3 = N3.frac (35161686676141889933115782872365071589520763215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_de898f9ca462485d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P06AtanH4 = N3.frac (206772493406810248921823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_550750c5c8cd642b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-112403537717126720089 : Int) * (206772493406810248921823 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-23241959761516731868113553072847576564602247 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH4) = N3.frac (-23241959761516731868113553072847576564602247) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-23241959761516731868113553072847576564602247 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35161686676141889933115782872365071589520763215 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH4)) = N3.frac (35161686676141889933115782872365071589520763215) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35161686676141889933115782872365071589520763215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35161686676141889933115782872365071589520763215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH4)) = q11EdgeS004G039082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P06AtanDown ^ 2) 3 2 q11EdgeS004G039082P06AtanH4 q11EdgeS004G039082P06AtanH3 q11EdgeS004G039082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7ad6bfed15d8161 : q11EdgeS004G039082P06AtanH2 = N3.frac (4651049270211350809520032197216696901420340306067633211737515712045997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanH2_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 2 4 = q11EdgeS004G039082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH2 = N3.frac (4651049270211350809520032197216696901420340306067633211737515712045997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e7ad6bfed15d8161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P06AtanH3 = N3.frac (35161686676141889933115782872365071589520763215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_de898f9ca462485d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-112403537717126720089 : Int) * (35161686676141889933115782872365071589520763215 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3952297974499506981205633321890822557458993027504194122736952726135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH3) = N3.frac (-3952297974499506981205633321890822557458993027504194122736952726135) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3952297974499506981205633321890822557458993027504194122736952726135 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4651049270211350809520032197216696901420340306067633211737515712045997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH3)) = N3.frac (4651049270211350809520032197216696901420340306067633211737515712045997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4651049270211350809520032197216696901420340306067633211737515712045997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4651049270211350809520032197216696901420340306067633211737515712045997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH3)) = q11EdgeS004G039082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P06AtanDown ^ 2) 2 3 q11EdgeS004G039082P06AtanH3 q11EdgeS004G039082P06AtanH2 q11EdgeS004G039082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aca15fc7a40110f3 : q11EdgeS004G039082P06AtanH1 = N3.frac (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanH1_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 1 5 = q11EdgeS004G039082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH1 = N3.frac (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aca15fc7a40110f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P06AtanH2 = N3.frac (4651049270211350809520032197216696901420340306067633211737515712045997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e7ad6bfed15d8161
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-112403537717126720089 : Int) * (4651049270211350809520032197216696901420340306067633211737515712045997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-522794392068416276656867989170293973108272417847682543418454872163453068864038216111933733 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH2) = N3.frac (-522794392068416276656867989170293973108272417847682543418454872163453068864038216111933733) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-522794392068416276656867989170293973108272417847682543418454872163453068864038216111933733 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH2)) = N3.frac (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH2)) = q11EdgeS004G039082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P06AtanDown ^ 2) 1 4 q11EdgeS004G039082P06AtanH2 q11EdgeS004G039082P06AtanH1 q11EdgeS004G039082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc4f2622ad6617d5 : q11EdgeS004G039082P06AtanH0 = N3.frac (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanH0_exact : hsum (-q11EdgeS004G039082P06AtanDown ^ 2) 0 6 = q11EdgeS004G039082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge8 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (-112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P06AtanH0 = N3.frac (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc4f2622ad6617d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P06AtanH1 = N3.frac (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aca15fc7a40110f3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-112403537717126720089 : Int) * (146525740149577298075846555142881692027794602249912090549377933815605947007801830261502064347 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-16470011559432920800707915096231973398133038162057239452472150294886586018368706016254137194526475910666735566883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH1) = N3.frac (-16470011559432920800707915096231973398133038162057239452472150294886586018368706016254137194526475910666735566883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-16470011559432920800707915096231973398133038162057239452472150294886586018368706016254137194526475910666735566883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH1)) = N3.frac (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P06AtanDown ^ 2)) * q11EdgeS004G039082P06AtanH1)) = q11EdgeS004G039082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P06AtanDown ^ 2) 0 5 q11EdgeS004G039082P06AtanH1 q11EdgeS004G039082P06AtanH0 q11EdgeS004G039082P06AtanH1_exact hBridge33
theorem q11EdgeS004G039082P06AtanP0_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a4b9d9bfba298b2b : q11EdgeS004G039082P06AtanP1 = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanP1_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP1 = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a4b9d9bfba298b2b
  have hBridge2 : q11EdgeS004G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge10 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (112403537717126720089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06AtanP0 * (q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112403537717126720089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (112403537717126720089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P06AtanP0 * (q11EdgeS004G039082P06AtanDown ^ 2)) = q11EdgeS004G039082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06AtanDown ^ 2) 0 q11EdgeS004G039082P06AtanP0 q11EdgeS004G039082P06AtanP1 q11EdgeS004G039082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aafa664d2104db2b : q11EdgeS004G039082P06AtanP2 = N3.frac (12634555291325529144695842251606956167921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanP2_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP2 = N3.frac (12634555291325529144695842251606956167921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aafa664d2104db2b
  have hBridge2 : q11EdgeS004G039082P06AtanP1 = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a4b9d9bfba298b2b
  have hBridge3 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge10 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112403537717126720089 : Int) * (112403537717126720089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (12634555291325529144695842251606956167921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06AtanP1 * (q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (12634555291325529144695842251606956167921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12634555291325529144695842251606956167921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (12634555291325529144695842251606956167921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P06AtanP1 * (q11EdgeS004G039082P06AtanDown ^ 2)) = q11EdgeS004G039082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06AtanDown ^ 2) 1 q11EdgeS004G039082P06AtanP1 q11EdgeS004G039082P06AtanP2 q11EdgeS004G039082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3d7164f098949f3 : q11EdgeS004G039082P06AtanP3 = N3.frac (1420168712227632090111794047002772652488527502854975048064969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanP3_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP3 = N3.frac (1420168712227632090111794047002772652488527502854975048064969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d3d7164f098949f3
  have hBridge2 : q11EdgeS004G039082P06AtanP2 = N3.frac (12634555291325529144695842251606956167921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aafa664d2104db2b
  have hBridge3 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge10 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12634555291325529144695842251606956167921 : Int) * (112403537717126720089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1420168712227632090111794047002772652488527502854975048064969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06AtanP2 * (q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (1420168712227632090111794047002772652488527502854975048064969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1420168712227632090111794047002772652488527502854975048064969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1420168712227632090111794047002772652488527502854975048064969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P06AtanP2 * (q11EdgeS004G039082P06AtanDown ^ 2)) = q11EdgeS004G039082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06AtanDown ^ 2) 2 q11EdgeS004G039082P06AtanP2 q11EdgeS004G039082P06AtanP3 q11EdgeS004G039082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b5934cdac71bcfb9 : q11EdgeS004G039082P06AtanP4 = N3.frac (159631987409561926636089085835530449209156196610721125272905361050119345149462241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanP4_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP4 = N3.frac (159631987409561926636089085835530449209156196610721125272905361050119345149462241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b5934cdac71bcfb9
  have hBridge2 : q11EdgeS004G039082P06AtanP3 = N3.frac (1420168712227632090111794047002772652488527502854975048064969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d3d7164f098949f3
  have hBridge3 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge10 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1420168712227632090111794047002772652488527502854975048064969 : Int) * (112403537717126720089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (159631987409561926636089085835530449209156196610721125272905361050119345149462241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06AtanP3 * (q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (159631987409561926636089085835530449209156196610721125272905361050119345149462241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159631987409561926636089085835530449209156196610721125272905361050119345149462241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (159631987409561926636089085835530449209156196610721125272905361050119345149462241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P06AtanP3 * (q11EdgeS004G039082P06AtanDown ^ 2)) = q11EdgeS004G039082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06AtanDown ^ 2) 3 q11EdgeS004G039082P06AtanP3 q11EdgeS004G039082P06AtanP4 q11EdgeS004G039082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6496ca9d735d7b50 : q11EdgeS004G039082P06AtanP5 = N3.frac (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanP5_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP5 = N3.frac (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6496ca9d735d7b50
  have hBridge2 : q11EdgeS004G039082P06AtanP4 = N3.frac (159631987409561926636089085835530449209156196610721125272905361050119345149462241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b5934cdac71bcfb9
  have hBridge3 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge10 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159631987409561926636089085835530449209156196610721125272905361050119345149462241 : Int) * (112403537717126720089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06AtanP4 * (q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P06AtanP4 * (q11EdgeS004G039082P06AtanDown ^ 2)) = q11EdgeS004G039082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06AtanDown ^ 2) 4 q11EdgeS004G039082P06AtanP4 q11EdgeS004G039082P06AtanP5 q11EdgeS004G039082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6473094769516ad0 : q11EdgeS004G039082P06AtanP6 = N3.frac (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanP6_exact : (q11EdgeS004G039082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P06AtanP6 = N3.frac (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6473094769516ad0
  have hBridge2 : q11EdgeS004G039082P06AtanP5 = N3.frac (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6496ca9d735d7b50
  have hBridge3 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602053467 : Int) * (10602053467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (112403537717126720089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P06AtanDown ^ 2) = (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanDown) := pow_two q11EdgeS004G039082P06AtanDown
  have hBridge10 : (q11EdgeS004G039082P06AtanDown ^ 2) = N3.frac (112403537717126720089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17943200117650591726738613059880433985952348425363453824031111748317355256499768265388805370481659449 : Int) * (112403537717126720089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P06AtanP5 * (q11EdgeS004G039082P06AtanDown ^ 2)) = N3.frac (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P06AtanP5 * (q11EdgeS004G039082P06AtanDown ^ 2)) = q11EdgeS004G039082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P06AtanDown ^ 2) 5 q11EdgeS004G039082P06AtanP5 q11EdgeS004G039082P06AtanP6 q11EdgeS004G039082P06AtanP5_exact hBridge19
def q11EdgeS004G039082P06AtanSeries : QI := ⟨((21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973 : Rat) / (45045 * 2 ^ 481)), ((21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G039082P06AtanShifted : QI := ⟨((14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G039082P06AtanPositive : QI := ⟨((14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G039082P06AtanValue : QI := ⟨((594434727109 : Rat) / 1099511627776), ((594434727111 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fe6b93d6a074fff9 : q11EdgeS004G039082P06AtanSeries.lo = N3.frac (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97dcb34c7b46d3fb : q11EdgeS004G039082P06AtanSeries.hi = N3.frac (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanSeries_exact : atser q11EdgeS004G039082P06AtanRatio = q11EdgeS004G039082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P06AtanRatio q11EdgeS004G039082P06AtanDown q11EdgeS004G039082P06AtanUp q11EdgeS004G039082P06AtanH0 q11EdgeS004G039082P06AtanP6 q11EdgeS004G039082P06AtanSeries
    q11EdgeS004G039082P06AtanDown_exact q11EdgeS004G039082P06AtanUp_exact q11EdgeS004G039082P06AtanH0_exact q11EdgeS004G039082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P06AtanDown = N3.frac (10602053467) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G039082P06AtanUp = N3.frac (84816427737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P06AtanH0 = N3.frac (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc4f2622ad6617d5
  have hBridge7 : q11EdgeS004G039082P06AtanP6 = N3.frac (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6473094769516ad0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (10602053467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10602053467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10602053467 : Int) * (8316534838935371185067631559207822093655168754572486992996309383256836188532280388743904100914374445439123668877277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (88172347022561038661578181801777906001555980596885307826908926614962771864079728936898416248214761459404063431062094615369359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanH0) = N3.frac (88172347022561038661578181801777906001555980596885307826908926614962771864079728936898416248214761459404063431062094615369359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10602053467 : Int) * (2016879171190290888499685343931054121777008055319125047685090017109360265679175632478738518593576811368572051791244970961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) = N3.frac (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) / (13 : Rat)) = N3.frac (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((88172347022561038661578181801777906001555980596885307826908926614962771864079728936898416248214761459404063431062094615369359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanH0) - ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) / (13 : Rat))) = N3.frac (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((88172347022561038661578181801777906001555980596885307826908926614962771864079728936898416248214761459404063431062094615369359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (21383060809438110031156599429033319760750568453783057503216248940101382322895945124023127514841474996900974336532672304623384371787 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (21651871087355331222144612062741309764087691776184031313325762903546357800787564225805736509942401457596006483475226833745859301537106866970176366883 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanH0) + ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) / (13 : Rat))) = N3.frac (21651871087355331222144612062741309764087691776184031313325762903546357800787564225805736509942401457596006483475226833745859301537106866970176366883) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84816427737 : Int) * 137438953472 - (10602053467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G039082P06AtanUp - q11EdgeS004G039082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((21651871087355331222144612062741309764087691776184031313325762903546357800787564225805736509942401457596006483475226833745859301537106866970176366883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanH0) + ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P06AtanUp - q11EdgeS004G039082P06AtanDown)) = N3.frac (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P06AtanSeries.lo = N3.frac (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe6b93d6a074fff9
  have hBridge52 : q11EdgeS004G039082P06AtanSeries.hi = N3.frac (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_97dcb34c7b46d3fb
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanH0) - ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) / (13 : Rat))) = q11EdgeS004G039082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanH0) + ((q11EdgeS004G039082P06AtanDown * q11EdgeS004G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P06AtanUp - q11EdgeS004G039082P06AtanDown)) = q11EdgeS004G039082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_473bcabe70cc9c2e : q11EdgeS004G039082P06AtanShifted.lo = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c1b354aa47ae2da : q11EdgeS004G039082P06AtanShifted.hi = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanShifted_exact : atanS q11EdgeS004G039082P06AtanReduced = q11EdgeS004G039082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P06AtanReduced q11EdgeS004G039082P06AtanRatio q11EdgeS004G039082P06AtanIndex q11EdgeS004G039082P06AtanSeries q11EdgeS004G039082P06AtanShifted
    q11EdgeS004G039082P06AtanIndex_exact q11EdgeS004G039082P06AtanRatio_exact q11EdgeS004G039082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P06AtanSeries.lo = N3.frac (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe6b93d6a074fff9
  have hBridge9 : q11EdgeS004G039082P06AtanSeries.hi = N3.frac (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_97dcb34c7b46d3fb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (21651871087355183037533202656638793848853648575278089311886378186957860512182409323226238841042691977322328632053498309993707130118035826916479882973 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G039082P06AtanSeries.lo) = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (21651871087611115990393796534497515161949528996886842056233264794369636910335157169032830333819184862903830544496199863322064457670044883613621266723 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G039082P06AtanSeries.hi) = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P06AtanShifted.lo = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_473bcabe70cc9c2e
  have hBridge21 : q11EdgeS004G039082P06AtanShifted.hi = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c1b354aa47ae2da
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G039082P06AtanSeries.lo) = q11EdgeS004G039082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G039082P06AtanSeries.hi) = q11EdgeS004G039082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_91cee3e0e0f6690f : q11EdgeS004G039082P06AtanPositive.lo = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e25c6e321b686a53 : q11EdgeS004G039082P06AtanPositive.hi = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P06AtanPositive_exact : atanP q11EdgeS004G039082P06AtanMagnitude = q11EdgeS004G039082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P06AtanMagnitude q11EdgeS004G039082P06AtanReduced q11EdgeS004G039082P06AtanShifted q11EdgeS004G039082P06AtanPositive
    q11EdgeS004G039082P06AtanReduced_exact q11EdgeS004G039082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P06AtanMagnitude = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hInt5 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (4531876845222806217561 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3017559090127193782439 rfl
  have hBridge8 : q11EdgeS004G039082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P06AtanShifted.lo = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_473bcabe70cc9c2e
  have hBridge10 : q11EdgeS004G039082P06AtanShifted.hi = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c1b354aa47ae2da
  have hBridge11 : q11EdgeS004G039082P06AtanPositive.lo = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91cee3e0e0f6690f
  have hBridge12 : q11EdgeS004G039082P06AtanPositive.hi = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e25c6e321b686a53
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082P06AtanShifted.lo = q11EdgeS004G039082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082P06AtanShifted.hi = q11EdgeS004G039082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082P06AtanValue_exact : atanI q11EdgeS004G039082P06AtanArgument = q11EdgeS004G039082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P06AtanArgument q11EdgeS004G039082P06AtanMagnitude q11EdgeS004G039082P06AtanPositive q11EdgeS004G039082P06AtanValue
    q11EdgeS004G039082P06AtanMagnitude_exact q11EdgeS004G039082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P06AtanArgument = N3.frac (4531876845222806217561) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (4531876845222806217561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4531876845222806217561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P06AtanPositive.lo = N3.frac (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91cee3e0e0f6690f
  have hBridge10 : q11EdgeS004G039082P06AtanPositive.hi = N3.frac (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e25c6e321b686a53
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (594434727109 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14915395996736377508323878436080486497579971405591580823744562925636390430253898908887144732882152383826210051343819071367242944199548347522771358335563830631858176 rfl
  have hInt13 : (14500365153597357128239768455707207441160377214666012651986038070342404992883335278826071084829493070664106815442119975383464626648768669227773713245309615884557901 : Int) * 1099511627776 < ((594434727109 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11905580918429308157299604690756896055987076349906089443446508631661291373475414437655058867523539877086571494746070708357918429792139581940012641664436169368141823 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P06AtanPositive.lo) = N3.frac (594434727109) 1099511627776 := root129_rdn_cert (594434727109 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((594434727111 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2986186861787135287239078675254904163922943235608347174939309380747050615630380609423006919314147063765864291061965747692963022691214208597173772870600107136909311 rfl
  have hInt17 : (2900073030724352959330621083962881022480828962297384413195054938708458714052391262619066321777123848551654910475884542428723605714899618919288879075586029805772887 : Int) * 1099511627776 ≤ (594434727111 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2378008521246001845885617950112572346790466315491186878498904930712485745115482059885433800766991388416692018156012208252069252107123377295383027129399892863090688 rfl
  have hBridge18 : (rup q11EdgeS004G039082P06AtanPositive.hi) = N3.frac (594434727111) 1099511627776 := root129_rup_cert (594434727111 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P06AtanValue.lo = N3.frac (594434727109) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082P06AtanValue.hi = N3.frac (594434727111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (594434727109 : Int) * 1099511627776 = (594434727109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P06AtanPositive.lo) = q11EdgeS004G039082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (594434727111 : Int) * 1099511627776 = (594434727111 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P06AtanPositive.hi) = q11EdgeS004G039082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P06 : EV := ⟨⟨((36657613815 : Rat) / 549755813888), ((36657613823 : Rat) / 549755813888)⟩, ⟨((450648433757 : Rat) / 2199023255552), ((225324216899 : Rat) / 1099511627776)⟩, ⟨((594434727109 : Rat) / 1099511627776), ((594434727111 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082P06AtU_exact : edge q11EdgeS004G039082P06U q11EdgeS004G039082Y = q11EdgeS004G039082P06 := by
  refine q11Edge082_exact q11EdgeS004G039082P06U q11EdgeS004G039082Y q11EdgeS004G039082P06LogArgument q11EdgeS004G039082P06AtanArgument q11EdgeS004G039082P06LogValue q11EdgeS004G039082P06AtanValue q11EdgeS004G039082P06
    q11EdgeS004G039082P06LogArgument_exact q11EdgeS004G039082P06AtanArgument_exact q11EdgeS004G039082P06LogValue_exact q11EdgeS004G039082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P06U = N3.frac (4531876845222806217561) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (4531876845222806217561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4531876845222806217561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P06LogValue.lo = N3.frac (450648433757) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082P06LogValue.hi = N3.frac (225324216899) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (450648433757 : Int) * (2199023255552 : Int) = (450648433757 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) = N3.frac (450648433757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (225324216899 : Int) * (1099511627776 : Int) = (225324216899 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) = N3.frac (225324216899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P06AtanValue.lo = N3.frac (594434727109) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082P06AtanValue.hi = N3.frac (594434727111) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((450648433757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1748374821795 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1748374821795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4531876845222806217561 : Int) * (-1748374821795 : Int) * (3155001165324053808496223715328000 : Int) = (-1584683874332662123539606274908399 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1584683874332662123539606274908399) (3155001165324053808496223715328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (594434727109 : Int) * (12324223302047085189438373888 : Int) = (7011948265713524088129921875 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.lo) = N3.frac (7011948265713524088129921875) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1584683874332662123539606274908399 : Int) * 12324223302047085189438373888 + (7011948265713524088129921875 : Int) * 3155001165324053808496223715328000) * (3155001165324053808496223715328000 : Int) = (210374881690000043021653725091601 : Int) * 3155001165324053808496223715328000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.lo)) = N3.frac (210374881690000043021653725091601) (3155001165324053808496223715328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((225324216899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-874187410877 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) - (1 : Rat)) = N3.frac (-874187410877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4531876845222806217561 : Int) * (-874187410877 : Int) * (7887502913310134521240559288320000 : Int) = (-3961709685738751833521948159810997 : Int) * 7173642109874103445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) - (1 : Rat))) = N3.frac (-3961709685738751833521948159810997) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (594434727111 : Int) * (12324223302047085189438373888 : Int) = (7011948265737116075427890625 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.hi) = N3.frac (7011948265737116075427890625) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3961709685738751833521948159810997 : Int) * 12324223302047085189438373888 + (7011948265737116075427890625 : Int) * 7887502913310134521240559288320000) * (7887502913310134521240559288320000 : Int) = (525937204333002454751901840189003 : Int) * 7887502913310134521240559288320000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.hi)) = N3.frac (525937204333002454751901840189003) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3155001165324053808496223715328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (73315227630 : Int) * 3155001165324053808496223715328000 ≤ (210374881690000043021653725091601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1507097439979447206203590103269376 rfl
  have hInt80 : (210374881690000043021653725091601 : Int) * 1099511627776 < ((73315227630 : Int)+1) * 3155001165324053808496223715328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647903725344606602292633612058623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.lo))) = N3.frac (73315227630) 1099511627776 := root129_rdn_cert (73315227630 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7887502913310134521240559288320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((73315227646 : Int)-1) * 7887502913310134521240559288320000 < (525937204333002454751901840189003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4205036471342686507680514418147327 rfl
  have hInt84 : (525937204333002454751901840189003 : Int) * 1099511627776 ≤ (73315227646 : Int) * 7887502913310134521240559288320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3682466441967448013560044870172672 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.hi))) = N3.frac (73315227646) 1099511627776 := root129_rup_cert (73315227646 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P06.g.lo = N3.frac (36657613815) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (73315227630 : Int) * 549755813888 = (36657613815 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.lo))) = q11EdgeS004G039082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P06.g.hi = N3.frac (36657613823) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (73315227646 : Int) * 549755813888 = (36657613823 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P06AtanValue.hi))) = q11EdgeS004G039082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P06.l.lo = N3.frac (450648433757) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (450648433757 : Int) * 2199023255552 = (450648433757 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.lo) = q11EdgeS004G039082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P06.l.hi = N3.frac (225324216899) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (225324216899 : Int) * 1099511627776 = (225324216899 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P06LogValue.hi) = q11EdgeS004G039082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P06.a.lo = N3.frac (594434727109) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (594434727109 : Int) * 1099511627776 = (594434727109 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082P06AtanValue.lo = q11EdgeS004G039082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P06.a.hi = N3.frac (594434727111) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (594434727111 : Int) * 1099511627776 = (594434727111 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082P06AtanValue.hi = q11EdgeS004G039082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P06_exact : edge (q11EdgeS004G039082X - pinnedEdge 6) q11EdgeS004G039082Y = q11EdgeS004G039082P06 := by
  rw [q11EdgeS004G039082P06U_exact]
  exact q11EdgeS004G039082P06AtU_exact

end Li2Lean.P0.Q11Data
end
