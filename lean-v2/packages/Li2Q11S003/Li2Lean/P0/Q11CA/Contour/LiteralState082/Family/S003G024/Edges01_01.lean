/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082P01U : Rat := ((5048374479006994453463 : Rat) / 2557360093284473622500)
def q11EdgeS003G024082P01LogArgument : Rat := ((26238090043271912991094998663933246072692369 : Rat) / 6540090646723971628466219026898272506250000)
def q11EdgeS003G024082P01AtanArgument : Rat := ((5048374479006994453463 : Rat) / 867182312425000000000)
theorem q11EdgeS003G024082P01U_exact : q11EdgeS003G024082X - pinnedEdge 1 = q11EdgeS003G024082P01U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (12 : Int) * 5114720186568947245000) * (2557360093284473622500 : Int) = (5048374479006994453463 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 1) = N3.frac (5048374479006994453463) (2557360093284473622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P01U = N3.frac (5048374479006994453463) (2557360093284473622500) := rfl
  have hInt9 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5048374479006994453463 : Int) * 2557360093284473622500 = (5048374479006994453463 : Int) * 2557360093284473622500 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 1) = q11EdgeS003G024082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P01LogArgument_exact : q11EdgeS003G024082P01U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P01LogArgument := by
  have hBridge1 : q11EdgeS003G024082P01U = N3.frac (5048374479006994453463) (2557360093284473622500) := rfl
  have hInt2 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048374479006994453463 : Int) * (5048374479006994453463 : Int) * (6540090646723971628466219026898272506250000 : Int) = (25486084880289142681714373663933246072692369 : Int) * 2557360093284473622500 * 2557360093284473622500 := rfl
  have hBridge6 : (q11EdgeS003G024082P01U * q11EdgeS003G024082P01U) = N3.frac (25486084880289142681714373663933246072692369) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01U ^ 2) = (q11EdgeS003G024082P01U * q11EdgeS003G024082P01U) := pow_two q11EdgeS003G024082P01U
  have hBridge8 : (q11EdgeS003G024082P01U ^ 2) = N3.frac (25486084880289142681714373663933246072692369) (6540090646723971628466219026898272506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25486084880289142681714373663933246072692369 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 6540090646723971628466219026898272506250000) * (6540090646723971628466219026898272506250000 : Int) = (26238090043271912991094998663933246072692369 : Int) * 6540090646723971628466219026898272506250000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P01U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (26238090043271912991094998663933246072692369) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P01LogArgument = N3.frac (26238090043271912991094998663933246072692369) (6540090646723971628466219026898272506250000) := rfl
  have hInt23 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26238090043271912991094998663933246072692369 : Int) * 6540090646723971628466219026898272506250000 = (26238090043271912991094998663933246072692369 : Int) * 6540090646723971628466219026898272506250000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P01U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P01AtanArgument_exact : q11EdgeS003G024082P01U / q11EdgeS003G024082Y = q11EdgeS003G024082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P01U = N3.frac (5048374479006994453463) (2557360093284473622500) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (867182312425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5048374479006994453463 : Int) * 1022944037313789449 * (867182312425000000000 : Int) = (5048374479006994453463 : Int) * 2557360093284473622500 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P01U / q11EdgeS003G024082Y) = N3.frac (5048374479006994453463) (867182312425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P01AtanArgument = N3.frac (5048374479006994453463) (867182312425000000000) := rfl
  have hInt10 : (867182312425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (867182312425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5048374479006994453463 : Int) * 867182312425000000000 = (5048374479006994453463 : Int) * 867182312425000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P01U / q11EdgeS003G024082Y) = q11EdgeS003G024082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P01LogK : Int := 2
def q11EdgeS003G024082P01LogDown : Rat := ((551389243887 : Rat) / 549755813888)
def q11EdgeS003G024082P01LogUp : Rat := ((1102778487775 : Rat) / 1099511627776)
def q11EdgeS003G024082P01LogY : Rat := ((1633429999 : Rat) / 1101145057775)
theorem q11EdgeS003G024082P01LogK_exact : logRed q11EdgeS003G024082P01LogArgument = q11EdgeS003G024082P01LogK := by
  have hBridge1 : q11EdgeS003G024082P01LogArgument = N3.frac (26238090043271912991094998663933246072692369) (6540090646723971628466219026898272506250000) := rfl
  have hInt2 : (6540090646723971628466219026898272506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-480585261861765222651985678143708323022271 : Int) * 26238090043271912991094998663933246072692369 + (1928052691519614093747779162641257583967139 : Int) * 6540090646723971628466219026898272506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P01LogArgument.num = (26238090043271912991094998663933246072692369 : Int) ∧ q11EdgeS003G024082P01LogArgument.den = (6540090646723971628466219026898272506250000 : Nat) := N3.canonical hInt2 (-480585261861765222651985678143708323022271) (1928052691519614093747779162641257583967139) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26238090043271912991094998663933246072692369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26238090043271912991094998663933246072692369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26238090043271912991094998663933246072692369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6540090646723971628466219026898272506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6540090646723971628466219026898272506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6540090646723971628466219026898272506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26238090043271912991094998663933246072692369 : Int) * 1 * (26160362586895886513864876107593090025000000 : Int) = (26238090043271912991094998663933246072692369 : Int) * 6540090646723971628466219026898272506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P01LogArgument / pow2z (2 : Int)) = N3.frac (26238090043271912991094998663933246072692369) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26238090043271912991094998663933246072692369 : Int) * 3 ≤ (4 : Int) * 26160362586895886513864876107593090025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25927180217767807082174508438572621881922893 rfl
  have hBridge42 : (q11EdgeS003G024082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt45 : (2 : Int) * 26160362586895886513864876107593090025000000 ≤ (26238090043271912991094998663933246072692369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26393544956023965945555243776613558168077107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26238090043271912991094998663933246072692369 : Int) - (Nat.log2 6540090646723971628466219026898272506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G024082P01LogDown_exact : rdn (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK) = q11EdgeS003G024082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogArgument = N3.frac (26238090043271912991094998663933246072692369) (6540090646723971628466219026898272506250000) := rfl
  have hInt10 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26238090043271912991094998663933246072692369 : Int) * 1 * (26160362586895886513864876107593090025000000 : Int) = (26238090043271912991094998663933246072692369 : Int) * 6540090646723971628466219026898272506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK) = N3.frac (26238090043271912991094998663933246072692369) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26160362586895886513864876107593090025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1102778487774 : Int) * 26160362586895886513864876107593090025000000 ≤ (26238090043271912991094998663933246072692369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14586931279274215528417435288202007733641344 rfl
  have hInt18 : (26238090043271912991094998663933246072692369 : Int) * 1099511627776 < ((1102778487774 : Int)+1) * 26160362586895886513864876107593090025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11573431307621670985447440819391082291358655 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK)) = N3.frac (1102778487774) 1099511627776 := root129_rdn_cert (1102778487774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P01LogDown = N3.frac (551389243887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1102778487774 : Int) * 549755813888 = (551389243887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK)) = q11EdgeS003G024082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P01LogUp_exact : rup (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK) = q11EdgeS003G024082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogArgument = N3.frac (26238090043271912991094998663933246072692369) (6540090646723971628466219026898272506250000) := rfl
  have hInt10 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26238090043271912991094998663933246072692369 : Int) * 1 * (26160362586895886513864876107593090025000000 : Int) = (26238090043271912991094998663933246072692369 : Int) * 6540090646723971628466219026898272506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK) = N3.frac (26238090043271912991094998663933246072692369) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26160362586895886513864876107593090025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1102778487775 : Int)-1) * 26160362586895886513864876107593090025000000 < (26238090043271912991094998663933246072692369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14586931279274215528417435288202007733641343 rfl
  have hInt18 : (26238090043271912991094998663933246072692369 : Int) * 1099511627776 ≤ (1102778487775 : Int) * 26160362586895886513864876107593090025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11573431307621670985447440819391082291358656 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK)) = N3.frac (1102778487775) 1099511627776 := root129_rup_cert (1102778487775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P01LogUp = N3.frac (1102778487775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1102778487775 : Int) * 1099511627776 = (1102778487775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P01LogArgument / pow2z q11EdgeS003G024082P01LogK)) = q11EdgeS003G024082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P01LogY_exact : logCoordinate q11EdgeS003G024082P01LogDown = q11EdgeS003G024082P01LogY := by
  have hBridge1 : q11EdgeS003G024082P01LogDown = N3.frac (551389243887) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((551389243887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (1633429999 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P01LogDown - (1 : Rat)) = N3.frac (1633429999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((551389243887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1101145057775 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P01LogDown + (1 : Rat)) = N3.frac (1101145057775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1633429999 : Int) * 549755813888 * (1101145057775 : Int) = (1633429999 : Int) * 549755813888 * (1101145057775 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P01LogDown - (1 : Rat)) / (q11EdgeS003G024082P01LogDown + (1 : Rat))) = N3.frac (1633429999) (1101145057775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P01LogDown = ((q11EdgeS003G024082P01LogDown - (1 : Rat)) / (q11EdgeS003G024082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P01LogDown = N3.frac (1633429999) (1101145057775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt23 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1633429999 : Int) * 1101145057775 = (1633429999 : Int) * 1101145057775 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P01LogDown = q11EdgeS003G024082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P01LogH0 : Rat := ((259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884 : Rat) / 259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875)
def q11EdgeS003G024082P01LogH1 : Rat := ((71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009 : Rat) / 213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875)
def q11EdgeS003G024082P01LogH2 : Rat := ((35296616497367777691188463863629633590008438776866318478792255781441924384 : Rat) / 176482805099207161179294091034006848466071195859898629664111355160888671875)
def q11EdgeS003G024082P01LogH3 : Rat := ((20792946373101525414684804634458518367774365930009 : Rat) / 145550375507178148265992948547429469210931351171875)
def q11EdgeS003G024082P01LogH4 : Rat := ((13337748833727443665716884 : Rat) / 120039523387968500707111875)
def q11EdgeS003G024082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P01LogP1 : Rat := ((2668093561633140001 : Rat) / 1212520438262308087950625)
def q11EdgeS003G024082P01LogP2 : Rat := ((7118723253628214241160133382866280001 : Rat) / 1470205813203819679454474227751812820312437890625)
def q11EdgeS003G024082P01LogP3 : Rat := ((18993419680053556752688743867003010485879263463699420001 : Rat) / 1782654596961688496760546374080877257233042382423218481455670254150390625)
def q11EdgeS003G024082P01LogP4 : Rat := ((50676220761747068662219435551179880689632974196951587099388627804132560001 : Rat) / 2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625)
def q11EdgeS003G024082P01LogP5 : Rat := ((135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001 : Rat) / 2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625)
def q11EdgeS003G024082P01LogP6 : Rat := ((360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001 : Rat) / 3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625)
theorem q11EdgeS003G024082P01LogH6_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 6 0 = q11EdgeS003G024082P01LogH6 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P01LogH5_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 5 1 = q11EdgeS003G024082P01LogH5 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2668093561633140001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1212520438262308087950625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH6)) = q11EdgeS003G024082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 5 0 q11EdgeS003G024082P01LogH6 q11EdgeS003G024082P01LogH5 q11EdgeS003G024082P01LogH6_exact hBridge32
theorem q11EdgeS003G024082P01LogH4_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 4 2 = q11EdgeS003G024082P01LogH4 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH4 = N3.frac (13337748833727443665716884) (120039523387968500707111875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13337724820885388967456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2668093561633140001 : Int) * (1 : Int) * (13337724820885388967456875 : Int) = (2668093561633140001 : Int) * 1212520438262308087950625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH5) = N3.frac (2668093561633140001) (13337724820885388967456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13337724820885388967456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120039523387968500707111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13337724820885388967456875 + (2668093561633140001 : Int) * 9) * (120039523387968500707111875 : Int) = (13337748833727443665716884 : Int) * 9 * 13337724820885388967456875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH5)) = N3.frac (13337748833727443665716884) (120039523387968500707111875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120039523387968500707111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120039523387968500707111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13337748833727443665716884 : Int) * 120039523387968500707111875 = (13337748833727443665716884 : Int) * 120039523387968500707111875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH5)) = q11EdgeS003G024082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 4 1 q11EdgeS003G024082P01LogH5 q11EdgeS003G024082P01LogH4 q11EdgeS003G024082P01LogH5_exact hBridge32
theorem q11EdgeS003G024082P01LogH3_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 3 3 = q11EdgeS003G024082P01LogH3 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH3 = N3.frac (20792946373101525414684804634458518367774365930009) (145550375507178148265992948547429469210931351171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P01LogH4 = N3.frac (13337748833727443665716884) (120039523387968500707111875) := rfl
  have hInt19 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120039523387968500707111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145550375507178148265992948547429469210931351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2668093561633140001 : Int) * (13337748833727443665716884 : Int) * (145550375507178148265992948547429469210931351171875 : Int) = (35586361789948114383413397165623355601476884 : Int) * 1212520438262308087950625 * 120039523387968500707111875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH4) = N3.frac (35586361789948114383413397165623355601476884) (145550375507178148265992948547429469210931351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145550375507178148265992948547429469210931351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145550375507178148265992948547429469210931351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145550375507178148265992948547429469210931351171875 + (35586361789948114383413397165623355601476884 : Int) * 7) * (145550375507178148265992948547429469210931351171875 : Int) = (20792946373101525414684804634458518367774365930009 : Int) * 7 * 145550375507178148265992948547429469210931351171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH4)) = N3.frac (20792946373101525414684804634458518367774365930009) (145550375507178148265992948547429469210931351171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145550375507178148265992948547429469210931351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145550375507178148265992948547429469210931351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20792946373101525414684804634458518367774365930009 : Int) * 145550375507178148265992948547429469210931351171875 = (20792946373101525414684804634458518367774365930009 : Int) * 145550375507178148265992948547429469210931351171875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH4)) = q11EdgeS003G024082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 3 2 q11EdgeS003G024082P01LogH4 q11EdgeS003G024082P01LogH3 q11EdgeS003G024082P01LogH4_exact hBridge32
theorem q11EdgeS003G024082P01LogH2_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 2 4 = q11EdgeS003G024082P01LogH2 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH2 = N3.frac (35296616497367777691188463863629633590008438776866318478792255781441924384) (176482805099207161179294091034006848466071195859898629664111355160888671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P01LogH3 = N3.frac (20792946373101525414684804634458518367774365930009) (145550375507178148265992948547429469210931351171875) := rfl
  have hInt19 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145550375507178148265992948547429469210931351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2668093561633140001 : Int) * (20792946373101525414684804634458518367774365930009 : Int) * (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) = (55477526345455329645656828263896794199604886592545969984749264190009 : Int) * 1212520438262308087950625 * 145550375507178148265992948547429469210931351171875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH3) = N3.frac (55477526345455329645656828263896794199604886592545969984749264190009) (176482805099207161179294091034006848466071195859898629664111355160888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176482805099207161179294091034006848466071195859898629664111355160888671875 + (55477526345455329645656828263896794199604886592545969984749264190009 : Int) * 5) * (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) = (35296616497367777691188463863629633590008438776866318478792255781441924384 : Int) * 5 * 176482805099207161179294091034006848466071195859898629664111355160888671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH3)) = N3.frac (35296616497367777691188463863629633590008438776866318478792255781441924384) (176482805099207161179294091034006848466071195859898629664111355160888671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35296616497367777691188463863629633590008438776866318478792255781441924384 : Int) * 176482805099207161179294091034006848466071195859898629664111355160888671875 = (35296616497367777691188463863629633590008438776866318478792255781441924384 : Int) * 176482805099207161179294091034006848466071195859898629664111355160888671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH3)) = q11EdgeS003G024082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 2 3 q11EdgeS003G024082P01LogH3 q11EdgeS003G024082P01LogH2 q11EdgeS003G024082P01LogH3_exact hBridge32
theorem q11EdgeS003G024082P01LogH1_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 1 5 = q11EdgeS003G024082P01LogH1 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH1 = N3.frac (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009) (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P01LogH2 = N3.frac (35296616497367777691188463863629633590008438776866318478792255781441924384) (176482805099207161179294091034006848466071195859898629664111355160888671875) := rfl
  have hInt19 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176482805099207161179294091034006848466071195859898629664111355160888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2668093561633140001 : Int) * (35296616497367777691188463863629633590008438776866318478792255781441924384 : Int) * (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) = (94174675224061040911179438136798249172097759511027316608234512365659069048653687209927684384 : Int) * 1212520438262308087950625 * 176482805099207161179294091034006848466071195859898629664111355160888671875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH2) = N3.frac (94174675224061040911179438136798249172097759511027316608234512365659069048653687209927684384) (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 + (94174675224061040911179438136798249172097759511027316608234512365659069048653687209927684384 : Int) * 3) * (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) = (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009 : Int) * 3 * 213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH2)) = N3.frac (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009) (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009 : Int) * 213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 = (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009 : Int) * 213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH2)) = q11EdgeS003G024082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 1 4 q11EdgeS003G024082P01LogH2 q11EdgeS003G024082P01LogH1 q11EdgeS003G024082P01LogH2_exact hBridge32
theorem q11EdgeS003G024082P01LogH0_exact : hsum (q11EdgeS003G024082P01LogY ^ 2) 0 6 = q11EdgeS003G024082P01LogH0 := by
  have hBridge1 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt2 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge6 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge8 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P01LogH0 = N3.frac (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884) (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P01LogH1 = N3.frac (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009) (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875) := rfl
  have hInt19 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2668093561633140001 : Int) * (71329763569559279956904281197585123939142808163914462090916392689807342273332189650127792203075009 : Int) * (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) = (190314482932755217038573196238083894485757208890012410359596234617179707208541730596281690032584535918499752401335009 : Int) * 1212520438262308087950625 * 213989008184652167687590110054440961422680908198464853190799353365884929842789422989321746826171875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH1) = N3.frac (190314482932755217038573196238083894485757208890012410359596234617179707208541730596281690032584535918499752401335009) (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 + (190314482932755217038573196238083894485757208890012410359596234617179707208541730596281690032584535918499752401335009 : Int) * 1) * (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) = (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884 : Int) * 1 * 259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH1)) = N3.frac (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884) (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884 : Int) * 259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 = (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884 : Int) * 259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P01LogY ^ 2) * q11EdgeS003G024082P01LogH1)) = q11EdgeS003G024082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 0 5 q11EdgeS003G024082P01LogH1 q11EdgeS003G024082P01LogH0 q11EdgeS003G024082P01LogH1_exact hBridge32
theorem q11EdgeS003G024082P01LogP0_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P01LogP0 := by
  have hBridge1 : q11EdgeS003G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P01LogP1_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P01LogP1 := by
  have hBridge1 : q11EdgeS003G024082P01LogP1 = N3.frac (2668093561633140001) (1212520438262308087950625) := rfl
  have hBridge2 : q11EdgeS003G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt4 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge8 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge10 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2668093561633140001 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1 * 1212520438262308087950625 := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogP0 * (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2668093561633140001 : Int) * 1212520438262308087950625 = (2668093561633140001 : Int) * 1212520438262308087950625 := rfl
  have hBridge19 : (q11EdgeS003G024082P01LogP0 * (q11EdgeS003G024082P01LogY ^ 2)) = q11EdgeS003G024082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 0 q11EdgeS003G024082P01LogP0 q11EdgeS003G024082P01LogP1 q11EdgeS003G024082P01LogP0_exact hBridge19
theorem q11EdgeS003G024082P01LogP2_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P01LogP2 := by
  have hBridge1 : q11EdgeS003G024082P01LogP2 = N3.frac (7118723253628214241160133382866280001) (1470205813203819679454474227751812820312437890625) := rfl
  have hBridge2 : q11EdgeS003G024082P01LogP1 = N3.frac (2668093561633140001) (1212520438262308087950625) := rfl
  have hBridge3 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt4 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge8 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge10 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge9.trans hBridge8
  have hInt11 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1470205813203819679454474227751812820312437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2668093561633140001 : Int) * (2668093561633140001 : Int) * (1470205813203819679454474227751812820312437890625 : Int) = (7118723253628214241160133382866280001 : Int) * 1212520438262308087950625 * 1212520438262308087950625 := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogP1 * (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (7118723253628214241160133382866280001) (1470205813203819679454474227751812820312437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1470205813203819679454474227751812820312437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1470205813203819679454474227751812820312437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7118723253628214241160133382866280001 : Int) * 1470205813203819679454474227751812820312437890625 = (7118723253628214241160133382866280001 : Int) * 1470205813203819679454474227751812820312437890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P01LogP1 * (q11EdgeS003G024082P01LogY ^ 2)) = q11EdgeS003G024082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 1 q11EdgeS003G024082P01LogP1 q11EdgeS003G024082P01LogP2 q11EdgeS003G024082P01LogP1_exact hBridge19
theorem q11EdgeS003G024082P01LogP3_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P01LogP3 := by
  have hBridge1 : q11EdgeS003G024082P01LogP3 = N3.frac (18993419680053556752688743867003010485879263463699420001) (1782654596961688496760546374080877257233042382423218481455670254150390625) := rfl
  have hBridge2 : q11EdgeS003G024082P01LogP2 = N3.frac (7118723253628214241160133382866280001) (1470205813203819679454474227751812820312437890625) := rfl
  have hBridge3 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt4 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge8 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge10 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge9.trans hBridge8
  have hInt11 : (1470205813203819679454474227751812820312437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1782654596961688496760546374080877257233042382423218481455670254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7118723253628214241160133382866280001 : Int) * (2668093561633140001 : Int) * (1782654596961688496760546374080877257233042382423218481455670254150390625 : Int) = (18993419680053556752688743867003010485879263463699420001 : Int) * 1470205813203819679454474227751812820312437890625 * 1212520438262308087950625 := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogP2 * (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (18993419680053556752688743867003010485879263463699420001) (1782654596961688496760546374080877257233042382423218481455670254150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1782654596961688496760546374080877257233042382423218481455670254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1782654596961688496760546374080877257233042382423218481455670254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18993419680053556752688743867003010485879263463699420001 : Int) * 1782654596961688496760546374080877257233042382423218481455670254150390625 = (18993419680053556752688743867003010485879263463699420001 : Int) * 1782654596961688496760546374080877257233042382423218481455670254150390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P01LogP2 * (q11EdgeS003G024082P01LogY ^ 2)) = q11EdgeS003G024082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 2 q11EdgeS003G024082P01LogP2 q11EdgeS003G024082P01LogP3 q11EdgeS003G024082P01LogP2_exact hBridge19
theorem q11EdgeS003G024082P01LogP4_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P01LogP4 := by
  have hBridge1 : q11EdgeS003G024082P01LogP4 = N3.frac (50676220761747068662219435551179880689632974196951587099388627804132560001) (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625) := rfl
  have hBridge2 : q11EdgeS003G024082P01LogP3 = N3.frac (18993419680053556752688743867003010485879263463699420001) (1782654596961688496760546374080877257233042382423218481455670254150390625) := rfl
  have hBridge3 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt4 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge8 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge10 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge9.trans hBridge8
  have hInt11 : (1782654596961688496760546374080877257233042382423218481455670254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18993419680053556752688743867003010485879263463699420001 : Int) * (2668093561633140001 : Int) * (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 : Int) = (50676220761747068662219435551179880689632974196951587099388627804132560001 : Int) * 1782654596961688496760546374080877257233042382423218481455670254150390625 * 1212520438262308087950625 := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogP3 * (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (50676220761747068662219435551179880689632974196951587099388627804132560001) (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50676220761747068662219435551179880689632974196951587099388627804132560001 : Int) * 2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 = (50676220761747068662219435551179880689632974196951587099388627804132560001 : Int) * 2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P01LogP3 * (q11EdgeS003G024082P01LogY ^ 2)) = q11EdgeS003G024082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 3 q11EdgeS003G024082P01LogP3 q11EdgeS003G024082P01LogP4 q11EdgeS003G024082P01LogP3_exact hBridge19
theorem q11EdgeS003G024082P01LogP5_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P01LogP5 := by
  have hBridge1 : q11EdgeS003G024082P01LogP5 = N3.frac (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001) (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625) := rfl
  have hBridge2 : q11EdgeS003G024082P01LogP4 = N3.frac (50676220761747068662219435551179880689632974196951587099388627804132560001) (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625) := rfl
  have hBridge3 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt4 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge8 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge10 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge9.trans hBridge8
  have hInt11 : (2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50676220761747068662219435551179880689632974196951587099388627804132560001 : Int) * (2668093561633140001 : Int) * (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 : Int) = (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001 : Int) * 2161505133178304724117071818731726883057382911095604577684841953190756867098883060498199462890625 * 1212520438262308087950625 := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogP4 * (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001) (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001 : Int) * 2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 = (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001 : Int) * 2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P01LogP4 * (q11EdgeS003G024082P01LogY ^ 2)) = q11EdgeS003G024082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 4 q11EdgeS003G024082P01LogP4 q11EdgeS003G024082P01LogP5 q11EdgeS003G024082P01LogP4_exact hBridge19
theorem q11EdgeS003G024082P01LogP6_exact : (q11EdgeS003G024082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P01LogP6 := by
  have hBridge1 : q11EdgeS003G024082P01LogP6 = N3.frac (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001) (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625) := rfl
  have hBridge2 : q11EdgeS003G024082P01LogP5 = N3.frac (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001) (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625) := rfl
  have hBridge3 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hInt4 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge8 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge10 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge9.trans hBridge8
  have hInt11 : (2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135208898342317011472061319777702207707851443119179777341300366933890155436411370404165700001 : Int) * (2668093561633140001 : Int) * (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 : Int) = (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001 : Int) * 2620869151387586654763363244239887885918034149078460213251633331784844897346709339468841813177369048535118198394775390625 * 1212520438262308087950625 := rfl
  have hBridge15 : (q11EdgeS003G024082P01LogP5 * (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001) (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001 : Int) * 3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 = (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001 : Int) * 3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P01LogP5 * (q11EdgeS003G024082P01LogY ^ 2)) = q11EdgeS003G024082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01LogY ^ 2) 5 q11EdgeS003G024082P01LogP5 q11EdgeS003G024082P01LogP6 q11EdgeS003G024082P01LogP5_exact hBridge19
def q11EdgeS003G024082P01LogPositive : QI := ⟨((1527508785927 : Rat) / 1099511627776), ((1527508785929 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P01LogPositive_exact : logPos q11EdgeS003G024082P01LogArgument q11EdgeS003G024082P01LogK = q11EdgeS003G024082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P01LogArgument q11EdgeS003G024082P01LogK q11EdgeS003G024082P01LogDown q11EdgeS003G024082P01LogUp q11EdgeS003G024082P01LogY q11EdgeS003G024082P01LogH0 q11EdgeS003G024082P01LogP6 q11EdgeS003G024082P01LogPositive
    q11EdgeS003G024082P01LogDown_exact q11EdgeS003G024082P01LogUp_exact q11EdgeS003G024082P01LogY_exact q11EdgeS003G024082P01LogH0_exact q11EdgeS003G024082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P01LogDown = N3.frac (551389243887) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G024082P01LogUp = N3.frac (1102778487775) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P01LogY = N3.frac (1633429999) (1101145057775) := rfl
  have hBridge7 : q11EdgeS003G024082P01LogH0 = N3.frac (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884) (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875) := rfl
  have hBridge8 : q11EdgeS003G024082P01LogP6 = N3.frac (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001) (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (551389243887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551389243886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1101145057775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101145057774 rfl
  have hInt15 : (0 : Int) * 1101145057775 ≤ (1633429999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633429999 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G024082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1633429999 : Int) * (259466236301854011576789999752945138789779866515976451124322059442934262017031433149145935786249568389512620140835165006884 : Int) * (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) = (423819934103071161828022077719663178300444988573411548044024930431550052163545391831778012742187696708232030727131763436359367113116 : Int) * 1101145057775 * 259466045987371078821572961179748900705885380758767561111911699846699644837324224607415339504559535804976701641082763671875 := rfl
  have hBridge21 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0) = N3.frac (423819934103071161828022077719663178300444988573411548044024930431550052163545391831778012742187696708232030727131763436359367113116) (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (423819934103071161828022077719663178300444988573411548044024930431550052163545391831778012742187696708232030727131763436359367113116 : Int) * (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) = (847639868206142323656044155439326356600889977146823096088049860863100104327090783663556025484375393416464061454263526872718734226232 : Int) * 1 * 285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) = N3.frac (847639868206142323656044155439326356600889977146823096088049860863100104327090783663556025484375393416464061454263526872718734226232) (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3499281983613034634820284843997874977830152245886086121445061404214987326444024325919497452062836406867620593661634447764207459591734888897836208343505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1633429999 : Int) * (360749991142645754161033429681787127236918700096692589930066135728300328063001902269440122243830635263798840001 : Int) * (3499281983613034634820284843997874977830152245886086121445061404214987326444024325919497452062836406867620593661634447764207459591734888897836208343505859375 : Int) = (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * 1101145057775 * 3177857412068640054265882975254381650471329743044749072133718776082518685801149942794145645787858748370179591765397412255762834608554840087890625 := rfl
  have hBridge31 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) = N3.frac (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999) (3499281983613034634820284843997874977830152245886086121445061404214987326444024325919497452062836406867620593661634447764207459591734888897836208343505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1101145057775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1633429999 : Int) * (1633429999 : Int) * (1212520438262308087950625 : Int) = (2668093561633140001 : Int) * 1101145057775 * 1101145057775 := rfl
  have hBridge36 : (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) = N3.frac (2668093561633140001) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G024082P01LogY ^ 2) = (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogY) := pow_two q11EdgeS003G024082P01LogY
  have hBridge38 : (q11EdgeS003G024082P01LogY ^ 2) = N3.frac (2668093561633140001) (1212520438262308087950625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1212520438262308087950625 - (2668093561633140001 : Int) * 1) * (1212520438262308087950625 : Int) = (1212517770168746454810624 : Int) * 1 * 1212520438262308087950625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2)) = N3.frac (1212517770168746454810624) (1212520438262308087950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3499281983613034634820284843997874977830152245886086121445061404214987326444024325919497452062836406867620593661634447764207459591734888897836208343505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1212520438262308087950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3499274283609441955578861756833236877178327452248101562786265036007523411269855100570139664779635334964216824814848430757681331212124160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1212517770168746454810624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * 1212520438262308087950625 * (3499274283609441955578861756833236877178327452248101562786265036007523411269855100570139664779635334964216824814848430757681331212124160000000000000000000000 : Int) = (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * 3499281983613034634820284843997874977830152245886086121445061404214987326444024325919497452062836406867620593661634447764207459591734888897836208343505859375 * (1212517770168746454810624 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))) = N3.frac (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999) (3499274283609441955578861756833236877178327452248101562786265036007523411269855100570139664779635334964216824814848430757681331212124160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3499274283609441955578861756833236877178327452248101562786265036007523411269855100570139664779635334964216824814848430757681331212124160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * (1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 : Int) = (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * 1 * 3499274283609441955578861756833236877178327452248101562786265036007523411269855100570139664779635334964216824814848430757681331212124160000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2)))) = N3.frac (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999) (1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G024082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G024082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G024082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G024082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1102778487775 : Int) * 549755813888 - (551389243887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G024082P01LogUp - q11EdgeS003G024082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1102778487774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (551389243887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1102778487774 : Int) = (1 : Int) * 1099511627776 * (551389243887 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G024082P01LogUp - q11EdgeS003G024082P01LogDown) / q11EdgeS003G024082P01LogDown) = N3.frac (1) (1102778487774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((847639868206142323656044155439326356600889977146823096088049860863100104327090783663556025484375393416464061454263526872718734226232 : Int) * 1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 - (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * 285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125) * (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 : Int) = (19032933387100774320332888611774794988956524971403632949353540695516947184881505144064296420929831766637800279172593504180015590914615827728289835294153129 : Int) * 285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 * 1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) = N3.frac (19032933387100774320332888611774794988956524971403632949353540695516947184881505144064296420929831766637800279172593504180015590914615827728289835294153129) (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G024082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19032933387100774320332888611774794988956524971403632949353540695516947184881505144064296420929831766637800279172593504180015590914615827728289835294153129 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000) * (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 : Int) = (8912577313583060266950981588391515815685959773951379015309190813005685992130714129528720849833654057504017278827586408675025458928868874747124072089705273769 : Int) * 6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogK : Rat) * L2.lo)) = N3.frac (8912577313583060266950981588391515815685959773951379015309190813005685992130714129528720849833654057504017278827586408675025458928868874747124072089705273769) (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3849201711970386151136747932516560564896160197472911719064891539608275752396840610627153631257598868460638507296333273833449464333336576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((847639868206142323656044155439326356600889977146823096088049860863100104327090783663556025484375393416464061454263526872718734226232 : Int) * 1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 + (589259857671381863076611080884088117560812985062021877072775338152611469139648869160969676607300152315116303959034589999 : Int) * 285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125) * (3849201711970386151136747932516560564896160197472911719064891539608275752396840610627153631257598868460638507296333273833449464333336576000000000000000000000 : Int) = (11419760032260464592199733167064879586117288736922377306700880307297885578506037359334836972769386931473144381958580410774586426669439683148711320928687873 : Int) * 285709754199414533509345037254652435427774895878140979418371851968392539057467363781739440712169449929898251261099017117023468017578125 * 1749637141804720977789430878416618438589163726124050781393132518003761705634927550285069832389817667482108412407424215378840665606062080000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) = N3.frac (11419760032260464592199733167064879586117288736922377306700880307297885578506037359334836972769386931473144381958580410774586426669439683148711320928687873) (3849201711970386151136747932516560564896160197472911719064891539608275752396840610627153631257598868460638507296333273833449464333336576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3849201711970386151136747932516560564896160197472911719064891539608275752396840610627153631257598868460638507296333273833449464333336576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1102778487774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11419760032260464592199733167064879586117288736922377306700880307297885578506037359334836972769386931473144381958580410774586426669439683148711320928687873 : Int) * 1102778487774 + (1 : Int) * 3849201711970386151136747932516560564896160197472911719064891539608275752396840610627153631257598868460638507296333273833449464333336576000000000000000000000) * (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 : Int) = (1268862226194546926184265568494926941197587960283122795372546825770265000917247348964623364825803337623111445630905175683777288268273742572079035658743097 : Int) * 3849201711970386151136747932516560564896160197472911719064891539608275752396840610627153631257598868460638507296333273833449464333336576000000000000000000000 * 1102778487774 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogUp - q11EdgeS003G024082P01LogDown) / q11EdgeS003G024082P01LogDown)) = N3.frac (1268862226194546926184265568494926941197587960283122795372546825770265000917247348964623364825803337623111445630905175683777288268273742572079035658743097) (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G024082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1268862226194546926184265568494926941197587960283122795372546825770265000917247348964623364825803337623111445630905175683777288268273742572079035658743097 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000) * (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 : Int) = (594171820905925179769082890378693303021250415210618495078227511690331070601542731538965788203984494078032221933582403713398059845753298398050342178026892601 : Int) * 427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogUp - q11EdgeS003G024082P01LogDown) / q11EdgeS003G024082P01LogDown)) + ((q11EdgeS003G024082P01LogK : Rat) * L2.hi)) = N3.frac (594171820905925179769082890378693303021250415210618495078227511690331070601542731538965788203984494078032221933582403713398059845753298398050342178026892601) (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1527508785927 : Int) * 6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 ≤ (8912577313583060266950981588391515815685959773951379015309190813005685992130714129528720849833654057504017278827586408675025458928868874747124072089705273769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3802301261002587064363656249086428309557822171764789079648090175278916707425473773703888666510983123870309168728495634582980473633238957985415453844904607744 rfl
  have hInt114 : (8912577313583060266950981588391515815685959773951379015309190813005685992130714129528720849833654057504017278827586408675025458928868874747124072089705273769 : Int) * 1099511627776 < ((1527508785927 : Int)+1) * 6415336186617310251894579887527600941493600329121519531774819232680459587328067684378589385429331447434397512160555456389082440555560960000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2613034925614723187530923638441172631935778157356730452126729057401542879902593910674700718918348323564088343432059821806101966922322002014584546155095392255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogK : Rat) * L2.lo))) = N3.frac (1527508785927) 1099511627776 := root129_rdn_cert (1527508785927 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1527508785929 : Int)-1) * 427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 < (594171820905925179769082890378693303021250415210618495078227511690331070601542731538965788203984494078032221933582403713398059845753298398050342178026892601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252219769809913542888542424007782899271443219200499489275760316880057451006356476112135125385874419403700106015536456782595813321773520956137863628640485375 rfl
  have hInt118 : (594171820905925179769082890378693303021250415210618495078227511690331070601542731538965788203984494078032221933582403713398059845753298398050342178026892601 : Int) * 1099511627776 ≤ (1527508785929 : Int) * 427689079107820683459638659168506729432906688608101302118321282178697305821871178958572625695288763162293167477370363759272162703704064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175469309297907140571096235160723830161463469407601812842560965298639854815514702846437500309414343758593061461833906976676349381930543043862136371359514624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogUp - q11EdgeS003G024082P01LogDown) / q11EdgeS003G024082P01LogDown)) + ((q11EdgeS003G024082P01LogK : Rat) * L2.hi))) = N3.frac (1527508785929) 1099511627776 := root129_rup_cert (1527508785929 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G024082P01LogPositive.lo = N3.frac (1527508785927) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G024082P01LogPositive.hi = N3.frac (1527508785929) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1527508785927 : Int) * 1099511627776 = (1527508785927 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogK : Rat) * L2.lo))) = q11EdgeS003G024082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1527508785929 : Int) * 1099511627776 = (1527508785929 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P01LogY * q11EdgeS003G024082P01LogP6) / ((1 : Rat) - (q11EdgeS003G024082P01LogY ^ 2))))) + ((q11EdgeS003G024082P01LogUp - q11EdgeS003G024082P01LogDown) / q11EdgeS003G024082P01LogDown)) + ((q11EdgeS003G024082P01LogK : Rat) * L2.hi))) = q11EdgeS003G024082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G024082P01LogValue : QI := ⟨((1527508785927 : Rat) / 1099511627776), ((1527508785929 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P01LogValue_exact : logI q11EdgeS003G024082P01LogArgument = q11EdgeS003G024082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P01LogArgument q11EdgeS003G024082P01LogK q11EdgeS003G024082P01LogPositive q11EdgeS003G024082P01LogValue q11EdgeS003G024082P01LogK_exact q11EdgeS003G024082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P01LogArgument = N3.frac (26238090043271912991094998663933246072692369) (6540090646723971628466219026898272506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6540090646723971628466219026898272506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6540090646723971628466219026898272506249999 rfl
  have hInt7 : (0 : Int) * 6540090646723971628466219026898272506250000 < (26238090043271912991094998663933246072692369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26238090043271912991094998663933246072692368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P01LogPositive.lo = N3.frac (1527508785927) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082P01LogPositive.hi = N3.frac (1527508785929) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082P01LogValue.lo = N3.frac (1527508785927) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082P01LogValue.hi = N3.frac (1527508785929) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1527508785927 : Int) * 1099511627776 = (1527508785927 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082P01LogPositive.lo = q11EdgeS003G024082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1527508785929 : Int) * 1099511627776 = (1527508785929 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082P01LogPositive.hi = q11EdgeS003G024082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P01AtanMagnitude : Rat := ((5048374479006994453463 : Rat) / 867182312425000000000)
def q11EdgeS003G024082P01AtanReduced : Rat := ((867182312425000000000 : Rat) / 5048374479006994453463)
def q11EdgeS003G024082P01AtanRatio : Rat := ((-1579645229306994453463 : Rat) / 21060680228452977813852)
def q11EdgeS003G024082P01AtanDown : Rat := ((-20617072651 : Rat) / 274877906944)
def q11EdgeS003G024082P01AtanUp : Rat := ((-82468290603 : Rat) / 1099511627776)
def q11EdgeS003G024082P01AtanIndex : Nat := 1
theorem q11EdgeS003G024082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P01AtanArgument = q11EdgeS003G024082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P01AtanArgument = N3.frac (5048374479006994453463) (867182312425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (867182312425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867182312424999999999 rfl
  have hInt5 : (0 : Int) * 867182312425000000000 ≤ (5048374479006994453463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5048374479006994453463 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P01AtanMagnitude = N3.frac (5048374479006994453463) (867182312425000000000) := rfl
  have hInt8 : (867182312425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (867182312425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048374479006994453463 : Int) * 867182312425000000000 = (5048374479006994453463 : Int) * 867182312425000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P01AtanArgument = q11EdgeS003G024082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P01AtanMagnitude = q11EdgeS003G024082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P01AtanMagnitude = N3.frac (5048374479006994453463) (867182312425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (867182312425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867182312424999999999 rfl
  have hInt5 : (1 : Int) * 867182312425000000000 < (5048374479006994453463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4181192166581994453462 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (867182312425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 867182312425000000000 * (5048374479006994453463 : Int) = (867182312425000000000 : Int) * 1 * (5048374479006994453463 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P01AtanMagnitude) = N3.frac (867182312425000000000) (5048374479006994453463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P01AtanReduced = N3.frac (867182312425000000000) (5048374479006994453463) := rfl
  have hInt14 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (867182312425000000000 : Int) * 5048374479006994453463 = (867182312425000000000 : Int) * 5048374479006994453463 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P01AtanMagnitude) = q11EdgeS003G024082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P01AtanIndex_exact : atIdx q11EdgeS003G024082P01AtanReduced = q11EdgeS003G024082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P01AtanReduced = N3.frac (867182312425000000000) (5048374479006994453463) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5048374479006994453463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5048374479006994453462 rfl
  have hInt12 : (1 : Int) * 5048374479006994453463 ≤ (867182312425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1889084020393005546537 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5048374479006994453463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5048374479006994453462 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (867182312425000000000 : Int) * 8 < (3 : Int) * 5048374479006994453463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8207664937620983360388 rfl
  have hBridge25 : q11EdgeS003G024082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P01AtanIndex]
theorem q11EdgeS003G024082P01AtanRatio_exact : (q11EdgeS003G024082P01AtanReduced - (q11EdgeS003G024082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P01AtanReduced * ((q11EdgeS003G024082P01AtanIndex : Rat) / 4)) = q11EdgeS003G024082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P01AtanReduced = N3.frac (867182312425000000000) (5048374479006994453463) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20193497916027977813852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((867182312425000000000 : Int) * 4 - (1 : Int) * 5048374479006994453463) * (20193497916027977813852 : Int) = (-1579645229306994453463 : Int) * 5048374479006994453463 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P01AtanReduced - ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1579645229306994453463) (20193497916027977813852) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (867182312425000000000 : Int) * (1 : Int) * (5048374479006994453463 : Int) = (216795578106250000000 : Int) * 5048374479006994453463 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P01AtanReduced * ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (216795578106250000000) (5048374479006994453463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5048374479006994453463 + (216795578106250000000 : Int) * 1) * (5048374479006994453463 : Int) = (5265170057113244453463 : Int) * 1 * 5048374479006994453463 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P01AtanReduced * ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5265170057113244453463) (5048374479006994453463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20193497916027977813852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5048374479006994453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21060680228452977813852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5265170057113244453463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1579645229306994453463 : Int) * 5048374479006994453463 * (21060680228452977813852 : Int) = (-1579645229306994453463 : Int) * 20193497916027977813852 * (5265170057113244453463 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P01AtanReduced - ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P01AtanReduced * ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1579645229306994453463) (21060680228452977813852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P01AtanRatio = N3.frac (-1579645229306994453463) (21060680228452977813852) := rfl
  have hInt35 : (21060680228452977813852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21060680228452977813852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1579645229306994453463 : Int) * 21060680228452977813852 = (-1579645229306994453463 : Int) * 21060680228452977813852 := rfl
  have hBridge38 : ((q11EdgeS003G024082P01AtanReduced - ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P01AtanReduced * ((q11EdgeS003G024082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P01AtanDown_exact : rdn q11EdgeS003G024082P01AtanRatio = q11EdgeS003G024082P01AtanDown := by
  have hBridge1 : q11EdgeS003G024082P01AtanRatio = N3.frac (-1579645229306994453463) (21060680228452977813852) := rfl
  have hInt2 : 0 < (21060680228452977813852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82468290604 : Int) * 21060680228452977813852 ≤ (-1579645229306994453463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14051031752604742458320 rfl
  have hInt4 : (-1579645229306994453463 : Int) * 1099511627776 < ((-82468290604 : Int)+1) * 21060680228452977813852 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7009648475848235355531 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P01AtanRatio) = N3.frac (-82468290604) 1099511627776 := root129_rdn_cert (-82468290604 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82468290604 : Int) * 274877906944 = (-20617072651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P01AtanRatio) = q11EdgeS003G024082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P01AtanUp_exact : rup q11EdgeS003G024082P01AtanRatio = q11EdgeS003G024082P01AtanUp := by
  have hBridge1 : q11EdgeS003G024082P01AtanRatio = N3.frac (-1579645229306994453463) (21060680228452977813852) := rfl
  have hInt2 : 0 < (21060680228452977813852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82468290603 : Int)-1) * 21060680228452977813852 < (-1579645229306994453463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14051031752604742458319 rfl
  have hInt4 : (-1579645229306994453463 : Int) * 1099511627776 ≤ (-82468290603 : Int) * 21060680228452977813852 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7009648475848235355532 rfl
  have hBridge5 : (rup q11EdgeS003G024082P01AtanRatio) = N3.frac (-82468290603) 1099511627776 := root129_rup_cert (-82468290603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P01AtanUp = N3.frac (-82468290603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82468290603 : Int) * 1099511627776 = (-82468290603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P01AtanRatio) = q11EdgeS003G024082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P01AtanH0 : Rat := ((1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G024082P01AtanH1 : Rat := ((5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G024082P01AtanH2 : Rat := ((42533701637998174737883369382105579490437010663059220864443629601878219 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G024082P01AtanH3 : Rat := ((562728467491969222178811880354774657299125850895 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G024082P01AtanH4 : Rat := ((827310927822788048100287 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G024082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P01AtanP1 : Rat := ((425063684696612167801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G024082P01AtanP2 : Rat := ((180679136047860925214706990096408581175601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G024082P01AtanP3 : Rat := ((76800139316304249830124046993709524421801031691438093659023401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G024082P01AtanP4 : Rat := ((32644950203001437234198415089967093645645905263734995139912518826272447495197711201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G024082P01AtanP5 : Rat := ((13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G024082P01AtanP6 : Rat := ((5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G024082P01AtanH6_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 6 0 = q11EdgeS003G024082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P01AtanH5_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 5 1 = q11EdgeS003G024082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-425063684696612167801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH6)) = q11EdgeS003G024082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P01AtanDown ^ 2) 5 0 q11EdgeS003G024082P01AtanH6 q11EdgeS003G024082P01AtanH5 q11EdgeS003G024082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8857fecf495c69b8 : q11EdgeS003G024082P01AtanH4 = N3.frac (827310927822788048100287) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanH4_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 4 2 = q11EdgeS003G024082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH4 = N3.frac (827310927822788048100287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8857fecf495c69b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-425063684696612167801 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-425063684696612167801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH5) = N3.frac (-425063684696612167801) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-425063684696612167801 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827310927822788048100287 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH5)) = N3.frac (827310927822788048100287) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827310927822788048100287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827310927822788048100287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH5)) = q11EdgeS003G024082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P01AtanDown ^ 2) 4 1 q11EdgeS003G024082P01AtanH5 q11EdgeS003G024082P01AtanH4 q11EdgeS003G024082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18fd82964fdbf266 : q11EdgeS003G024082P01AtanH3 = N3.frac (562728467491969222178811880354774657299125850895) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanH3_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 3 3 = q11EdgeS003G024082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH3 = N3.frac (562728467491969222178811880354774657299125850895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18fd82964fdbf266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P01AtanH4 = N3.frac (827310927822788048100287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8857fecf495c69b8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-425063684696612167801 : Int) * (827310927822788048100287 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-351659831370127245752766221032202386920258887 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH4) = N3.frac (-351659831370127245752766221032202386920258887) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-351659831370127245752766221032202386920258887 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562728467491969222178811880354774657299125850895 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH4)) = N3.frac (562728467491969222178811880354774657299125850895) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562728467491969222178811880354774657299125850895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562728467491969222178811880354774657299125850895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH4)) = q11EdgeS003G024082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P01AtanDown ^ 2) 3 2 q11EdgeS003G024082P01AtanH4 q11EdgeS003G024082P01AtanH3 q11EdgeS003G024082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a66e930e07c7ede : q11EdgeS003G024082P01AtanH2 = N3.frac (42533701637998174737883369382105579490437010663059220864443629601878219) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanH2_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 2 4 = q11EdgeS003G024082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH2 = N3.frac (42533701637998174737883369382105579490437010663059220864443629601878219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7a66e930e07c7ede
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P01AtanH3 = N3.frac (562728467491969222178811880354774657299125850895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18fd82964fdbf266
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-425063684696612167801 : Int) * (562728467491969222178811880354774657299125850895 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-34170776553687739373836503146703099320845220449009189124897806575985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH3) = N3.frac (-34170776553687739373836503146703099320845220449009189124897806575985) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-34170776553687739373836503146703099320845220449009189124897806575985 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42533701637998174737883369382105579490437010663059220864443629601878219 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH3)) = N3.frac (42533701637998174737883369382105579490437010663059220864443629601878219) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42533701637998174737883369382105579490437010663059220864443629601878219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42533701637998174737883369382105579490437010663059220864443629601878219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH3)) = q11EdgeS003G024082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P01AtanDown ^ 2) 2 3 q11EdgeS003G024082P01AtanH3 q11EdgeS003G024082P01AtanH2 q11EdgeS003G024082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e022388a8873c827 : q11EdgeS003G024082P01AtanH1 = N3.frac (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanH1_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 1 5 = q11EdgeS003G024082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH1 = N3.frac (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e022388a8873c827
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P01AtanH2 = N3.frac (42533701637998174737883369382105579490437010663059220864443629601878219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7a66e930e07c7ede
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-425063684696612167801 : Int) * (42533701637998174737883369382105579490437010663059220864443629601878219 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-18079531942033832642007292410128730198734596149077886077645910045727935066227876718795026419 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH2) = N3.frac (-18079531942033832642007292410128730198734596149077886077645910045727935066227876718795026419) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-18079531942033832642007292410128730198734596149077886077645910045727935066227876718795026419 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH2)) = N3.frac (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH2)) = q11EdgeS003G024082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P01AtanDown ^ 2) 1 4 q11EdgeS003G024082P01AtanH2 q11EdgeS003G024082P01AtanH1 q11EdgeS003G024082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_772a9fa39755f972 : q11EdgeS003G024082P01AtanH0 = N3.frac (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanH0_exact : hsum (-q11EdgeS003G024082P01AtanDown ^ 2) 0 6 = q11EdgeS003G024082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge8 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (-425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P01AtanH0 = N3.frac (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_772a9fa39755f972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P01AtanH1 = N3.frac (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e022388a8873c827
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-425063684696612167801 : Int) * (5359695445581009435106689324990629614977141963128993815601764876249838696308981027605374046221 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-2278211894950314454024541906071495574019633438739699118471516050082828426424753311392420961230244776459473581930021 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH1) = N3.frac (-2278211894950314454024541906071495574019633438739699118471516050082828426424753311392420961230244776459473581930021) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-2278211894950314454024541906071495574019633438739699118471516050082828426424753311392420961230244776459473581930021 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH1)) = N3.frac (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P01AtanDown ^ 2)) * q11EdgeS003G024082P01AtanH1)) = q11EdgeS003G024082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P01AtanDown ^ 2) 0 5 q11EdgeS003G024082P01AtanH1 q11EdgeS003G024082P01AtanH0 q11EdgeS003G024082P01AtanH1_exact hBridge33
theorem q11EdgeS003G024082P01AtanP0_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f8bd8dace8e2aa21 : q11EdgeS003G024082P01AtanP1 = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanP1_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP1 = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f8bd8dace8e2aa21
  have hBridge2 : q11EdgeS003G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge10 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (425063684696612167801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01AtanP0 * (q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425063684696612167801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (425063684696612167801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P01AtanP0 * (q11EdgeS003G024082P01AtanDown ^ 2)) = q11EdgeS003G024082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01AtanDown ^ 2) 0 q11EdgeS003G024082P01AtanP0 q11EdgeS003G024082P01AtanP1 q11EdgeS003G024082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9844570792a4aa5a : q11EdgeS003G024082P01AtanP2 = N3.frac (180679136047860925214706990096408581175601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanP2_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP2 = N3.frac (180679136047860925214706990096408581175601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9844570792a4aa5a
  have hBridge2 : q11EdgeS003G024082P01AtanP1 = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f8bd8dace8e2aa21
  have hBridge3 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge10 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425063684696612167801 : Int) * (425063684696612167801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (180679136047860925214706990096408581175601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01AtanP1 * (q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (180679136047860925214706990096408581175601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180679136047860925214706990096408581175601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (180679136047860925214706990096408581175601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P01AtanP1 * (q11EdgeS003G024082P01AtanDown ^ 2)) = q11EdgeS003G024082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01AtanDown ^ 2) 1 q11EdgeS003G024082P01AtanP1 q11EdgeS003G024082P01AtanP2 q11EdgeS003G024082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ef30ae31fd4f97c : q11EdgeS003G024082P01AtanP3 = N3.frac (76800139316304249830124046993709524421801031691438093659023401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanP3_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP3 = N3.frac (76800139316304249830124046993709524421801031691438093659023401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0ef30ae31fd4f97c
  have hBridge2 : q11EdgeS003G024082P01AtanP2 = N3.frac (180679136047860925214706990096408581175601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9844570792a4aa5a
  have hBridge3 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge10 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180679136047860925214706990096408581175601 : Int) * (425063684696612167801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (76800139316304249830124046993709524421801031691438093659023401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01AtanP2 * (q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (76800139316304249830124046993709524421801031691438093659023401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76800139316304249830124046993709524421801031691438093659023401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (76800139316304249830124046993709524421801031691438093659023401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P01AtanP2 * (q11EdgeS003G024082P01AtanDown ^ 2)) = q11EdgeS003G024082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01AtanDown ^ 2) 2 q11EdgeS003G024082P01AtanP2 q11EdgeS003G024082P01AtanP3 q11EdgeS003G024082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98a10ddcac52a7fc : q11EdgeS003G024082P01AtanP4 = N3.frac (32644950203001437234198415089967093645645905263734995139912518826272447495197711201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanP4_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP4 = N3.frac (32644950203001437234198415089967093645645905263734995139912518826272447495197711201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_98a10ddcac52a7fc
  have hBridge2 : q11EdgeS003G024082P01AtanP3 = N3.frac (76800139316304249830124046993709524421801031691438093659023401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0ef30ae31fd4f97c
  have hBridge3 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge10 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76800139316304249830124046993709524421801031691438093659023401 : Int) * (425063684696612167801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (32644950203001437234198415089967093645645905263734995139912518826272447495197711201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01AtanP3 * (q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (32644950203001437234198415089967093645645905263734995139912518826272447495197711201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32644950203001437234198415089967093645645905263734995139912518826272447495197711201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (32644950203001437234198415089967093645645905263734995139912518826272447495197711201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P01AtanP3 * (q11EdgeS003G024082P01AtanDown ^ 2)) = q11EdgeS003G024082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01AtanDown ^ 2) 3 q11EdgeS003G024082P01AtanP3 q11EdgeS003G024082P01AtanP4 q11EdgeS003G024082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7e9d0149c0fd775 : q11EdgeS003G024082P01AtanP5 = N3.frac (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanP5_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP5 = N3.frac (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c7e9d0149c0fd775
  have hBridge2 : q11EdgeS003G024082P01AtanP4 = N3.frac (32644950203001437234198415089967093645645905263734995139912518826272447495197711201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_98a10ddcac52a7fc
  have hBridge3 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge10 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32644950203001437234198415089967093645645905263734995139912518826272447495197711201 : Int) * (425063684696612167801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01AtanP4 * (q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P01AtanP4 * (q11EdgeS003G024082P01AtanDown ^ 2)) = q11EdgeS003G024082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01AtanDown ^ 2) 4 q11EdgeS003G024082P01AtanP4 q11EdgeS003G024082P01AtanP5 q11EdgeS003G024082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8c137376f5af75ab : q11EdgeS003G024082P01AtanP6 = N3.frac (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanP6_exact : (q11EdgeS003G024082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P01AtanP6 = N3.frac (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8c137376f5af75ab
  have hBridge2 : q11EdgeS003G024082P01AtanP5 = N3.frac (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c7e9d0149c0fd775
  have hBridge3 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20617072651 : Int) * (-20617072651 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (425063684696612167801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P01AtanDown ^ 2) = (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanDown) := pow_two q11EdgeS003G024082P01AtanDown
  have hBridge10 : (q11EdgeS003G024082P01AtanDown ^ 2) = N3.frac (425063684696612167801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13876182820025208296731675313536199932171646601167154824502822284415381557073185193332754620822149239001 : Int) * (425063684696612167801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P01AtanP5 * (q11EdgeS003G024082P01AtanDown ^ 2)) = N3.frac (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P01AtanP5 * (q11EdgeS003G024082P01AtanDown ^ 2)) = q11EdgeS003G024082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P01AtanDown ^ 2) 5 q11EdgeS003G024082P01AtanP5 q11EdgeS003G024082P01AtanP6 q11EdgeS003G024082P01AtanP5_exact hBridge19
def q11EdgeS003G024082P01AtanSeries : QI := ⟨((-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077 : Rat) / (6435 * 2 ^ 494)), ((-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G024082P01AtanShifted : QI := ⟨((5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563 : Rat) / (613689422607421875 * 2 ^ 494)), ((5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G024082P01AtanPositive : QI := ⟨((43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099 : Rat) / (613689422607421875 * 2 ^ 494)), ((43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G024082P01AtanValue : QI := ⟨((1540066101531 : Rat) / 1099511627776), ((1540066101533 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_abe187865d250552 : q11EdgeS003G024082P01AtanSeries.lo = N3.frac (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c13f45f5abd496e8 : q11EdgeS003G024082P01AtanSeries.hi = N3.frac (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanSeries_exact : atser q11EdgeS003G024082P01AtanRatio = q11EdgeS003G024082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P01AtanRatio q11EdgeS003G024082P01AtanDown q11EdgeS003G024082P01AtanUp q11EdgeS003G024082P01AtanH0 q11EdgeS003G024082P01AtanP6 q11EdgeS003G024082P01AtanSeries
    q11EdgeS003G024082P01AtanDown_exact q11EdgeS003G024082P01AtanUp_exact q11EdgeS003G024082P01AtanH0_exact q11EdgeS003G024082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P01AtanDown = N3.frac (-20617072651) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G024082P01AtanUp = N3.frac (-82468290603) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P01AtanH0 = N3.frac (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_772a9fa39755f972
  have hBridge7 : q11EdgeS003G024082P01AtanP6 = N3.frac (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8c137376f5af75ab
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20617072651 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20617072650 rfl
  have hBridge11 : q11EdgeS003G024082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-20617072651 : Int) * (1216721354806003886175858261192121556520634800241285057171178811143769188879270199979236441299271832860995579868187099 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-25085232568058530132276004333276503999609130457213446353298882092662897773099254980831216401773784211493075054332286423743929449 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanH0) = N3.frac (-25085232568058530132276004333276503999609130457213446353298882092662897773099254980831216401773784211493075054332286423743929449) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082P01AtanDown) = N3.frac (20617072651) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20617072651) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20617072651 : Int) * (5898261399003741806536884853316375413914358818476029429968268487667204614504434280313579259330151352677278693940429065606801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) = N3.frac (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) / (13 : Rat)) = N3.frac (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-25085232568058530132276004333276503999609130457213446353298882092662897773099254980831216401773784211493075054332286423743929449 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanH0) - (((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) / (13 : Rat))) = N3.frac (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-25085232568058530132276004333276503999609130457213446353298882092662897773099254980831216401773784211493075054332286423743929449 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (121604883777849043846216941732045190196662532052602819859669908034908655047320369918879962651456500032973378189944219511727461616699451 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-24640025590832984706789482460433968580134782785787299640222293299104758621942806768966841310650982205859934480787153396032073456659216385734637060740587 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanH0) + (((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) / (13 : Rat))) = N3.frac (-24640025590832984706789482460433968580134782785787299640222293299104758621942806768966841310650982205859934480787153396032073456659216385734637060740587) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-82468290603 : Int) * 274877906944 - (-20617072651 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G024082P01AtanUp - q11EdgeS003G024082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-24640025590832984706789482460433968580134782785787299640222293299104758621942806768966841310650982205859934480787153396032073456659216385734637060740587 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanH0) + (((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P01AtanUp - q11EdgeS003G024082P01AtanDown)) = N3.frac (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082P01AtanSeries.lo = N3.frac (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abe187865d250552
  have hBridge53 : q11EdgeS003G024082P01AtanSeries.hi = N3.frac (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c13f45f5abd496e8
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanH0) - (((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) / (13 : Rat))) = q11EdgeS003G024082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082P01AtanDown * q11EdgeS003G024082P01AtanH0) + (((-q11EdgeS003G024082P01AtanDown) * q11EdgeS003G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P01AtanUp - q11EdgeS003G024082P01AtanDown)) = q11EdgeS003G024082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8289941f4412cdce : q11EdgeS003G024082P01AtanShifted.lo = N3.frac (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a17ffef5974c2f1 : q11EdgeS003G024082P01AtanShifted.hi = N3.frac (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanShifted_exact : atanS q11EdgeS003G024082P01AtanReduced = q11EdgeS003G024082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P01AtanReduced q11EdgeS003G024082P01AtanRatio q11EdgeS003G024082P01AtanIndex q11EdgeS003G024082P01AtanSeries q11EdgeS003G024082P01AtanShifted
    q11EdgeS003G024082P01AtanIndex_exact q11EdgeS003G024082P01AtanRatio_exact q11EdgeS003G024082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P01AtanSeries.lo = N3.frac (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abe187865d250552
  have hBridge9 : q11EdgeS003G024082P01AtanSeries.hi = N3.frac (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c13f45f5abd496e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-24640025590833105095624422530987376334907097510525594336129025375896419695151761328535338157817201897022959422722186039676481501436532995921637593197077 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P01AtanSeries.lo) = N3.frac (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-24640025590533643446575579718630135063094186998359095982236828229158429698312252284550219509908323683533978093946608959133748793939069495399908400813547 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P01AtanSeries.hi) = N3.frac (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P01AtanShifted.lo = N3.frac (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8289941f4412cdce
  have hBridge21 : q11EdgeS003G024082P01AtanShifted.hi = N3.frac (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a17ffef5974c2f1
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P01AtanSeries.lo) = q11EdgeS003G024082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P01AtanSeries.hi) = q11EdgeS003G024082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d2d410b05b906ae6 : q11EdgeS003G024082P01AtanPositive.lo = N3.frac (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f17447e0a578608d : q11EdgeS003G024082P01AtanPositive.hi = N3.frac (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P01AtanPositive_exact : atanP q11EdgeS003G024082P01AtanMagnitude = q11EdgeS003G024082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P01AtanMagnitude q11EdgeS003G024082P01AtanReduced q11EdgeS003G024082P01AtanShifted q11EdgeS003G024082P01AtanPositive
    q11EdgeS003G024082P01AtanReduced_exact q11EdgeS003G024082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P01AtanMagnitude = N3.frac (5048374479006994453463) (867182312425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (867182312425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867182312424999999999 rfl
  have hInt7 : (1 : Int) * 867182312425000000000 < (5048374479006994453463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4181192166581994453462 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P01AtanShifted.lo = N3.frac (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8289941f4412cdce
  have hBridge24 : q11EdgeS003G024082P01AtanShifted.hi = N3.frac (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a17ffef5974c2f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5339584818815743814197245142510061599915963153505663457031625038301339407158418765341273979205579939990555349989851178209911171050362086422228844572172135700116642821 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P01AtanShifted.hi) = N3.frac (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5339584818787184925789814378796810862631696168779432514218871121734065069690303467304870270411021344594509767799886943891674455100946876313353667659191661155656557563 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P01AtanShifted.lo) = N3.frac (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P01AtanPositive.lo = N3.frac (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2d410b05b906ae6
  have hBridge46 : q11EdgeS003G024082P01AtanPositive.hi = N3.frac (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f17447e0a578608d
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P01AtanShifted.hi) = q11EdgeS003G024082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P01AtanShifted.lo) = q11EdgeS003G024082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P01AtanValue_exact : atanI q11EdgeS003G024082P01AtanArgument = q11EdgeS003G024082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P01AtanArgument q11EdgeS003G024082P01AtanMagnitude q11EdgeS003G024082P01AtanPositive q11EdgeS003G024082P01AtanValue
    q11EdgeS003G024082P01AtanMagnitude_exact q11EdgeS003G024082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P01AtanArgument = N3.frac (5048374479006994453463) (867182312425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (867182312425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867182312424999999999 rfl
  have hInt7 : (0 : Int) * 867182312425000000000 ≤ (5048374479006994453463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5048374479006994453463 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P01AtanPositive.lo = N3.frac (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2d410b05b906ae6
  have hBridge10 : q11EdgeS003G024082P01AtanPositive.hi = N3.frac (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f17447e0a578608d
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1540066101531 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18308333969820017681360448512502819416280156782413635216887360408539818421378616477359895596176086703463631004171279008714231889440234847686131404131092214739657293824 rfl
  have hInt13 : (43964894070165293942971611179968757414704461896097165586083799915467205884488261156763897760210643295409416394849470312508362467478504543959763555074840098339455919099 : Int) * 1099511627776 < ((1540066101531 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13079872157185310457609204883933157423551451105163066901516819333943411483785745656193494674470117725307441342338489144929842678522609083479458099868907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P01AtanPositive.lo) = N3.frac (1540066101531) 1099511627776 := root129_rdn_cert (1540066101531 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1540066101533 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18320957895700512905127172039441070314671302212846597987710384438478222139766975772641662912288261959281775898498154025560291738067599340301430525425933702531280535551 rfl
  have hInt17 : (43964894070193852831535982974317034792683577147805576413095711871472363732548397353512717618531023701473228928392665568970454545160468594836859104827634792539743951877 : Int) * 1099511627776 ≤ (1540066101533 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13067248231304815233842481356994906525160305674730104130693795304005007765397386360911727358357942469489296448011614128083782829895244590864158978574066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G024082P01AtanPositive.hi) = N3.frac (1540066101533) 1099511627776 := root129_rup_cert (1540066101533 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P01AtanValue.lo = N3.frac (1540066101531) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P01AtanValue.hi = N3.frac (1540066101533) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1540066101531 : Int) * 1099511627776 = (1540066101531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P01AtanPositive.lo) = q11EdgeS003G024082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1540066101533 : Int) * 1099511627776 = (1540066101533 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P01AtanPositive.hi) = q11EdgeS003G024082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P01 : EV := ⟨⟨((-70289313793 : Rat) / 549755813888), ((-140578627583 : Rat) / 1099511627776)⟩, ⟨((1527508785927 : Rat) / 2199023255552), ((1527508785929 : Rat) / 2199023255552)⟩, ⟨((1540066101531 : Rat) / 1099511627776), ((1540066101533 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P01AtU_exact : edge q11EdgeS003G024082P01U q11EdgeS003G024082Y = q11EdgeS003G024082P01 := by
  refine q11Edge082_exact q11EdgeS003G024082P01U q11EdgeS003G024082Y q11EdgeS003G024082P01LogArgument q11EdgeS003G024082P01AtanArgument q11EdgeS003G024082P01LogValue q11EdgeS003G024082P01AtanValue q11EdgeS003G024082P01
    q11EdgeS003G024082P01LogArgument_exact q11EdgeS003G024082P01AtanArgument_exact q11EdgeS003G024082P01LogValue_exact q11EdgeS003G024082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P01U = N3.frac (5048374479006994453463) (2557360093284473622500) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (2557360093284473622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557360093284473622499 rfl
  have hInt18 : (0 : Int) * 2557360093284473622500 ≤ (5048374479006994453463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5048374479006994453463 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P01LogValue.lo = N3.frac (1527508785927) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082P01LogValue.hi = N3.frac (1527508785929) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1527508785927 : Int) * (2199023255552 : Int) = (1527508785927 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) = N3.frac (1527508785927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1527508785929 : Int) * (2199023255552 : Int) = (1527508785929 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) = N3.frac (1527508785929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P01AtanValue.lo = N3.frac (1540066101531) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P01AtanValue.hi = N3.frac (1540066101533) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1527508785927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-671514469625 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) - (1 : Rat)) = N3.frac (-671514469625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44989554543625516782436965416960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5048374479006994453463 : Int) * (-671514469625 : Int) * (44989554543625516782436965416960 : Int) = (-27120452085910140616660185516491 : Int) * 2557360093284473622500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) - (1 : Rat))) = N3.frac (-27120452085910140616660185516491) (44989554543625516782436965416960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1540066101531 : Int) * (8787022371801858746569719808 : Int) = (4173494010040648165070859375 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.lo) = N3.frac (4173494010040648165070859375) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44989554543625516782436965416960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44989554543625516782436965416960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27120452085910140616660185516491 : Int) * 8787022371801858746569719808 + (4173494010040648165070859375 : Int) * 44989554543625516782436965416960) * (44989554543625516782436965416960 : Int) = (-5752162754502022011497385516491 : Int) * 44989554543625516782436965416960 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.lo)) = N3.frac (-5752162754502022011497385516491) (44989554543625516782436965416960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1527508785929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-671514469623 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) - (1 : Rat)) = N3.frac (-671514469623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5048374479006994453463 : Int) * (-671514469623 : Int) * (5623694317953189597804620677120000 : Int) = (-3390056510728670828124509200654449 : Int) * 2557360093284473622500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3390056510728670828124509200654449) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1540066101533 : Int) * (8787022371801858746569719808 : Int) = (4173494010046068054523515625 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.hi) = N3.frac (4173494010046068054523515625) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3390056510728670828124509200654449 : Int) * 8787022371801858746569719808 + (4173494010046068054523515625 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (-719020344299187273229459200654449 : Int) * 5623694317953189597804620677120000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.hi)) = N3.frac (-719020344299187273229459200654449) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44989554543625516782436965416960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-140578627586 : Int) * 44989554543625516782436965416960 ≤ (-5752162754502022011497385516491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13367619860127010465555146604544 rfl
  have hInt80 : (-5752162754502022011497385516491 : Int) * 1099511627776 < ((-140578627586 : Int)+1) * 44989554543625516782436965416960 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31621934683498506316881818812415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.lo))) = N3.frac (-140578627586) 1099511627776 := root129_rdn_cert (-140578627586 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-140578627583 : Int)-1) * 5623694317953189597804620677120000 < (-719020344299187273229459200654449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338964872332960095485365191704575 rfl
  have hInt84 : (-719020344299187273229459200654449 : Int) * 1099511627776 ≤ (-140578627583 : Int) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284729445620229502319255485415424 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.hi))) = N3.frac (-140578627583) 1099511627776 := root129_rup_cert (-140578627583 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P01.g.lo = N3.frac (-70289313793) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-140578627586 : Int) * 549755813888 = (-70289313793 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.lo))) = q11EdgeS003G024082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P01.g.hi = N3.frac (-140578627583) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-140578627583 : Int) * 1099511627776 = (-140578627583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P01AtanValue.hi))) = q11EdgeS003G024082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P01.l.lo = N3.frac (1527508785927) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1527508785927 : Int) * 2199023255552 = (1527508785927 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.lo) = q11EdgeS003G024082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P01.l.hi = N3.frac (1527508785929) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1527508785929 : Int) * 2199023255552 = (1527508785929 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P01LogValue.hi) = q11EdgeS003G024082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P01.a.lo = N3.frac (1540066101531) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1540066101531 : Int) * 1099511627776 = (1540066101531 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P01AtanValue.lo = q11EdgeS003G024082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P01.a.hi = N3.frac (1540066101533) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1540066101533 : Int) * 1099511627776 = (1540066101533 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P01AtanValue.hi = q11EdgeS003G024082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P01_exact : edge (q11EdgeS003G024082X - pinnedEdge 1) q11EdgeS003G024082Y = q11EdgeS003G024082P01 := by
  rw [q11EdgeS003G024082P01U_exact]
  exact q11EdgeS003G024082P01AtU_exact

end Li2Lean.P0.Q11Data
end
