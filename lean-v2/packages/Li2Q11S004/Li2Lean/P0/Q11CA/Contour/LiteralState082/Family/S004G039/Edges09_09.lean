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
def q11EdgeS004G039082F00U : Rat := ((15292340010033961385061 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082F00LogArgument : Rat := ((290849645924439427574750346556895261513973721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082F00AtanArgument : Rat := ((15292340010033961385061 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082F00U_exact : q11EdgeS004G039082X + frequencyEdge 0 = q11EdgeS004G039082F00U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 2 + (1 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (15292340010033961385061 : Int) * 7173642109874103445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G039082X + frequencyEdge 0) = N3.frac (15292340010033961385061) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082F00U = N3.frac (15292340010033961385061) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15292340010033961385061 : Int) * 7173642109874103445000 = (15292340010033961385061 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X + frequencyEdge 0) = q11EdgeS004G039082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082F00LogArgument_exact : q11EdgeS004G039082F00U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082F00LogArgument := by
  have hBridge1 : q11EdgeS004G039082F00U = N3.frac (15292340010033961385061) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15292340010033961385061 : Int) * (15292340010033961385061 : Int) * (51461141120558978443111987842560868025000000 : Int) = (233855662982485498195127846556895261513973721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082F00U * q11EdgeS004G039082F00U) = N3.frac (233855662982485498195127846556895261513973721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00U ^ 2) = (q11EdgeS004G039082F00U * q11EdgeS004G039082F00U) := pow_two q11EdgeS004G039082F00U
  have hBridge8 : (q11EdgeS004G039082F00U ^ 2) = N3.frac (233855662982485498195127846556895261513973721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((233855662982485498195127846556895261513973721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (290849645924439427574750346556895261513973721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082F00U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (290849645924439427574750346556895261513973721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082F00LogArgument = N3.frac (290849645924439427574750346556895261513973721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290849645924439427574750346556895261513973721 : Int) * 51461141120558978443111987842560868025000000 = (290849645924439427574750346556895261513973721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082F00U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082F00AtanArgument_exact : q11EdgeS004G039082F00U / q11EdgeS004G039082Y = q11EdgeS004G039082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G039082F00U = N3.frac (15292340010033961385061) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15292340010033961385061 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (15292340010033961385061 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082F00U / q11EdgeS004G039082Y) = N3.frac (15292340010033961385061) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082F00AtanArgument = N3.frac (15292340010033961385061) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15292340010033961385061 : Int) * 7549435935350000000000 = (15292340010033961385061 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082F00U / q11EdgeS004G039082Y) = q11EdgeS004G039082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082F00LogK : Int := 3
def q11EdgeS004G039082F00LogDown : Rat := ((388390833191 : Rat) / 549755813888)
def q11EdgeS004G039082F00LogUp : Rat := ((776781666383 : Rat) / 1099511627776)
def q11EdgeS004G039082F00LogY : Rat := ((-161364980697 : Rat) / 938146647079)
theorem q11EdgeS004G039082F00LogK_exact : logRed q11EdgeS004G039082F00LogArgument = q11EdgeS004G039082F00LogK := by
  have hBridge1 : q11EdgeS004G039082F00LogArgument = N3.frac (290849645924439427574750346556895261513973721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17351410343216136216970686795789776820823319 : Int) * 290849645924439427574750346556895261513973721 + (98067229850017981000671329992998056386663782 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082F00LogArgument.num = (290849645924439427574750346556895261513973721 : Int) ∧ q11EdgeS004G039082F00LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (-17351410343216136216970686795789776820823319) (98067229850017981000671329992998056386663782) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 290849645924439427574750346556895261513973721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (290849645924439427574750346556895261513973721 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 290849645924439427574750346556895261513973721 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205844564482235913772447951370243472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (290849645924439427574750346556895261513973721 : Int) * 1 * (205844564482235913772447951370243472100000000 : Int) = (290849645924439427574750346556895261513973721 : Int) * 51461141120558978443111987842560868025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082F00LogArgument / pow2z (2 : Int)) = N3.frac (290849645924439427574750346556895261513973721) (205844564482235913772447951370243472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (205844564482235913772447951370243472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205844564482235913772447951370243472099999999 rfl
  have hInt41 : (4 : Int) * 205844564482235913772447951370243472100000000 < (290849645924439427574750346556895261513973721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49170679844374627634459234189711896141921162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (147 : Int) - 145 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G039082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 290849645924439427574750346556895261513973721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082F00LogArgument (2) he hBridge42
theorem q11EdgeS004G039082F00LogDown_exact : rdn (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK) = q11EdgeS004G039082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogArgument = N3.frac (290849645924439427574750346556895261513973721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411689128964471827544895902740486944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290849645924439427574750346556895261513973721 : Int) * 1 * (411689128964471827544895902740486944200000000 : Int) = (290849645924439427574750346556895261513973721 : Int) * 51461141120558978443111987842560868025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK) = N3.frac (290849645924439427574750346556895261513973721) (411689128964471827544895902740486944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411689128964471827544895902740486944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (776781666382 : Int) * 411689128964471827544895902740486944200000000 ≤ (290849645924439427574750346556895261513973721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77111038210246210112376970179402262397674496 rfl
  have hInt18 : (290849645924439427574750346556895261513973721 : Int) * 1099511627776 < ((776781666382 : Int)+1) * 411689128964471827544895902740486944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334578090754225617432518932561084681802325503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK)) = N3.frac (776781666382) 1099511627776 := root129_rdn_cert (776781666382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F00LogDown = N3.frac (388390833191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776781666382 : Int) * 549755813888 = (388390833191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK)) = q11EdgeS004G039082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F00LogUp_exact : rup (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK) = q11EdgeS004G039082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogArgument = N3.frac (290849645924439427574750346556895261513973721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411689128964471827544895902740486944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290849645924439427574750346556895261513973721 : Int) * 1 * (411689128964471827544895902740486944200000000 : Int) = (290849645924439427574750346556895261513973721 : Int) * 51461141120558978443111987842560868025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK) = N3.frac (290849645924439427574750346556895261513973721) (411689128964471827544895902740486944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411689128964471827544895902740486944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((776781666383 : Int)-1) * 411689128964471827544895902740486944200000000 < (290849645924439427574750346556895261513973721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77111038210246210112376970179402262397674495 rfl
  have hInt18 : (290849645924439427574750346556895261513973721 : Int) * 1099511627776 ≤ (776781666383 : Int) * 411689128964471827544895902740486944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334578090754225617432518932561084681802325504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK)) = N3.frac (776781666383) 1099511627776 := root129_rup_cert (776781666383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F00LogUp = N3.frac (776781666383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776781666383 : Int) * 1099511627776 = (776781666383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082F00LogArgument / pow2z q11EdgeS004G039082F00LogK)) = q11EdgeS004G039082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F00LogY_exact : logCoordinate q11EdgeS004G039082F00LogDown = q11EdgeS004G039082F00LogY := by
  have hBridge1 : q11EdgeS004G039082F00LogDown = N3.frac (388390833191) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((388390833191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161364980697 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082F00LogDown - (1 : Rat)) = N3.frac (-161364980697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((388390833191 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (938146647079 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082F00LogDown + (1 : Rat)) = N3.frac (938146647079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-161364980697 : Int) * 549755813888 * (938146647079 : Int) = (-161364980697 : Int) * 549755813888 * (938146647079 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082F00LogDown - (1 : Rat)) / (q11EdgeS004G039082F00LogDown + (1 : Rat))) = N3.frac (-161364980697) (938146647079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082F00LogDown = ((q11EdgeS004G039082F00LogDown - (1 : Rat)) / (q11EdgeS004G039082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082F00LogDown = N3.frac (-161364980697) (938146647079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt23 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-161364980697 : Int) * 938146647079 = (-161364980697 : Int) * 938146647079 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082F00LogDown = q11EdgeS004G039082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082F00LogH0 : Rat := ((205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292 : Rat) / 203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385)
def q11EdgeS004G039082F00LogH1 : Rat := ((235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169 : Rat) / 693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955)
def q11EdgeS004G039082F00LogH2 : Rat := ((53630141387239270233939055744240890431485514677375931224293918257847005792 : Rat) / 262473289384936388802644268647574353411934588784963618488399433192638805585)
def q11EdgeS004G039082F00LogH3 : Rat := ((8721521316979329112663427336788093017617920400215 : Rat) / 59644945783600051469717678648470866422042868920237)
def q11EdgeS004G039082F00LogH4 : Rat := ((9915658358639356215006932 : Rat) / 87131794011131408143991859)
def q11EdgeS004G039082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F00LogP1 : Rat := ((26038656995343182605809 : Rat) / 880119131425569779232241)
def q11EdgeS004G039082F00LogP2 : Rat := ((678011658121134458343739465268839855480544481 : Rat) / 774609685501299369736593229200920343143413882081)
def q11EdgeS004G039082F00LogP3 : Rat := ((17654513004660108128690639502169702730375621350933422819891713490129 : Rat) / 681748803597237373513361736746946372498531399441463944125712813487373521)
def q11EdgeS004G039082F00LogP4 : Rat := ((459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361 : Rat) / 600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561)
def q11EdgeS004G039082F00LogP5 : Rat := ((11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049 : Rat) / 528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201)
def q11EdgeS004G039082F00LogP6 : Rat := ((311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641 : Rat) / 464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441)
theorem q11EdgeS004G039082F00LogH6_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 6 0 = q11EdgeS004G039082F00LogH6 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082F00LogH5_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 5 1 = q11EdgeS004G039082F00LogH5 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26038656995343182605809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 880119131425569779232241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH6)) = q11EdgeS004G039082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 5 0 q11EdgeS004G039082F00LogH6 q11EdgeS004G039082F00LogH5 q11EdgeS004G039082F00LogH6_exact hBridge32
theorem q11EdgeS004G039082F00LogH4_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 4 2 = q11EdgeS004G039082F00LogH4 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH4 = N3.frac (9915658358639356215006932) (87131794011131408143991859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9681310445681267571554651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26038656995343182605809 : Int) * (1 : Int) * (9681310445681267571554651 : Int) = (26038656995343182605809 : Int) * 880119131425569779232241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH5) = N3.frac (26038656995343182605809) (9681310445681267571554651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9681310445681267571554651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87131794011131408143991859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9681310445681267571554651 + (26038656995343182605809 : Int) * 9) * (87131794011131408143991859 : Int) = (9915658358639356215006932 : Int) * 9 * 9681310445681267571554651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH5)) = N3.frac (9915658358639356215006932) (87131794011131408143991859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87131794011131408143991859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87131794011131408143991859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9915658358639356215006932 : Int) * 87131794011131408143991859 = (9915658358639356215006932 : Int) * 87131794011131408143991859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH5)) = q11EdgeS004G039082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 4 1 q11EdgeS004G039082F00LogH5 q11EdgeS004G039082F00LogH4 q11EdgeS004G039082F00LogH5_exact hBridge32
theorem q11EdgeS004G039082F00LogH3_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 3 3 = q11EdgeS004G039082F00LogH3 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH3 = N3.frac (8721521316979329112663427336788093017617920400215) (59644945783600051469717678648470866422042868920237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F00LogH4 = N3.frac (9915658358639356215006932) (87131794011131408143991859) := rfl
  have hInt19 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87131794011131408143991859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8520706540514293067102525521210123774577552702891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26038656995343182605809 : Int) * (9915658358639356215006932 : Int) * (8520706540514293067102525521210123774577552702891 : Int) = (28687825209290863651557402225424177577195385332 : Int) * 880119131425569779232241 * 87131794011131408143991859 := rfl
  have hBridge23 : ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH4) = N3.frac (28687825209290863651557402225424177577195385332) (8520706540514293067102525521210123774577552702891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8520706540514293067102525521210123774577552702891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59644945783600051469717678648470866422042868920237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8520706540514293067102525521210123774577552702891 + (28687825209290863651557402225424177577195385332 : Int) * 7) * (59644945783600051469717678648470866422042868920237 : Int) = (8721521316979329112663427336788093017617920400215 : Int) * 7 * 8520706540514293067102525521210123774577552702891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH4)) = N3.frac (8721521316979329112663427336788093017617920400215) (59644945783600051469717678648470866422042868920237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59644945783600051469717678648470866422042868920237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59644945783600051469717678648470866422042868920237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8721521316979329112663427336788093017617920400215 : Int) * 59644945783600051469717678648470866422042868920237 = (8721521316979329112663427336788093017617920400215 : Int) * 59644945783600051469717678648470866422042868920237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH4)) = q11EdgeS004G039082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 3 2 q11EdgeS004G039082F00LogH4 q11EdgeS004G039082F00LogH3 q11EdgeS004G039082F00LogH4_exact hBridge32
theorem q11EdgeS004G039082F00LogH2_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 2 4 = q11EdgeS004G039082F00LogH2 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH2 = N3.frac (53630141387239270233939055744240890431485514677375931224293918257847005792) (262473289384936388802644268647574353411934588784963618488399433192638805585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F00LogH3 = N3.frac (8721521316979329112663427336788093017617920400215) (59644945783600051469717678648470866422042868920237) := rfl
  have hInt19 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59644945783600051469717678648470866422042868920237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52494657876987277760528853729514870682386917756992723697679886638527761117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26038656995343182605809 : Int) * (8721521316979329112663427336788093017617920400215 : Int) * (52494657876987277760528853729514870682386917756992723697679886638527761117 : Int) = (227096702050398494682040402945203949819719384076641505322806323863848935 : Int) * 880119131425569779232241 * 59644945783600051469717678648470866422042868920237 := rfl
  have hBridge23 : ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH3) = N3.frac (227096702050398494682040402945203949819719384076641505322806323863848935) (52494657876987277760528853729514870682386917756992723697679886638527761117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52494657876987277760528853729514870682386917756992723697679886638527761117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (262473289384936388802644268647574353411934588784963618488399433192638805585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52494657876987277760528853729514870682386917756992723697679886638527761117 + (227096702050398494682040402945203949819719384076641505322806323863848935 : Int) * 5) * (262473289384936388802644268647574353411934588784963618488399433192638805585 : Int) = (53630141387239270233939055744240890431485514677375931224293918257847005792 : Int) * 5 * 52494657876987277760528853729514870682386917756992723697679886638527761117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH3)) = N3.frac (53630141387239270233939055744240890431485514677375931224293918257847005792) (262473289384936388802644268647574353411934588784963618488399433192638805585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262473289384936388802644268647574353411934588784963618488399433192638805585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (262473289384936388802644268647574353411934588784963618488399433192638805585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53630141387239270233939055744240890431485514677375931224293918257847005792 : Int) * 262473289384936388802644268647574353411934588784963618488399433192638805585 = (53630141387239270233939055744240890431485514677375931224293918257847005792 : Int) * 262473289384936388802644268647574353411934588784963618488399433192638805585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH3)) = q11EdgeS004G039082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 2 3 q11EdgeS004G039082F00LogH3 q11EdgeS004G039082F00LogH2 q11EdgeS004G039082F00LogH3_exact hBridge32
theorem q11EdgeS004G039082F00LogH1_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 1 5 = q11EdgeS004G039082F00LogH1 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH1 = N3.frac (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169) (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F00LogH2 = N3.frac (53630141387239270233939055744240890431485514677375931224293918257847005792) (262473289384936388802644268647574353411934588784963618488399433192638805585) := rfl
  have hInt19 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262473289384936388802644268647574353411934588784963618488399433192638805585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231007763475882438821168888336080093078678509372830740093039589199555017737229080318724044562865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26038656995343182605809 : Int) * (53630141387239270233939055744240890431485514677375931224293918257847005792 : Int) * (231007763475882438821168888336080093078678509372830740093039589199555017737229080318724044562865985 : Int) = (1396456856194081759286830351157931726779634363618117613123919136596497305519505092049746875845728 : Int) * 880119131425569779232241 * 262473289384936388802644268647574353411934588784963618488399433192638805585 := rfl
  have hBridge23 : ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH2) = N3.frac (1396456856194081759286830351157931726779634363618117613123919136596497305519505092049746875845728) (231007763475882438821168888336080093078678509372830740093039589199555017737229080318724044562865985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231007763475882438821168888336080093078678509372830740093039589199555017737229080318724044562865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231007763475882438821168888336080093078678509372830740093039589199555017737229080318724044562865985 + (1396456856194081759286830351157931726779634363618117613123919136596497305519505092049746875845728 : Int) * 3) * (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 : Int) = (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169 : Int) * 3 * 231007763475882438821168888336080093078678509372830740093039589199555017737229080318724044562865985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH2)) = N3.frac (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169) (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169 : Int) * 693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 = (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169 : Int) * 693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH2)) = q11EdgeS004G039082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 1 4 q11EdgeS004G039082F00LogH2 q11EdgeS004G039082F00LogH1 q11EdgeS004G039082F00LogH2_exact hBridge32
theorem q11EdgeS004G039082F00LogH0_exact : hsum (q11EdgeS004G039082F00LogY ^ 2) 0 6 = q11EdgeS004G039082F00LogH0 := by
  have hBridge1 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt2 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge6 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge8 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F00LogH0 = N3.frac (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292) (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F00LogH1 = N3.frac (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169) (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955) := rfl
  have hInt19 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26038656995343182605809 : Int) * (235197134044464684099029379389553888259017412463685092932411346609344509653787595594873285190403169 : Int) * (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) = (2041405833223856184328614893304631697423889099987030544837649925794037067901571649951024212348190228948273374418903802907 : Int) * 880119131425569779232241 * 693023290427647316463506665008240279236035528118492220279118767598665053211687240956172133688597955 := rfl
  have hBridge23 : ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH1) = N3.frac (2041405833223856184328614893304631697423889099987030544837649925794037067901571649951024212348190228948273374418903802907) (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 + (2041405833223856184328614893304631697423889099987030544837649925794037067901571649951024212348190228948273374418903802907 : Int) * 1) * (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) = (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292 : Int) * 1 * 203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH1)) = N3.frac (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292) (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292 : Int) * 203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 = (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292 : Int) * 203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F00LogY ^ 2) * q11EdgeS004G039082F00LogH1)) = q11EdgeS004G039082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 0 5 q11EdgeS004G039082F00LogH1 q11EdgeS004G039082F00LogH0 q11EdgeS004G039082F00LogH1_exact hBridge32
theorem q11EdgeS004G039082F00LogP0_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F00LogP0 := by
  have hBridge1 : q11EdgeS004G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082F00LogP1_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F00LogP1 := by
  have hBridge1 : q11EdgeS004G039082F00LogP1 = N3.frac (26038656995343182605809) (880119131425569779232241) := rfl
  have hBridge2 : q11EdgeS004G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt4 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge8 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge10 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26038656995343182605809 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 1 * 880119131425569779232241 := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogP0 * (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26038656995343182605809 : Int) * 880119131425569779232241 = (26038656995343182605809 : Int) * 880119131425569779232241 := rfl
  have hBridge19 : (q11EdgeS004G039082F00LogP0 * (q11EdgeS004G039082F00LogY ^ 2)) = q11EdgeS004G039082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 0 q11EdgeS004G039082F00LogP0 q11EdgeS004G039082F00LogP1 q11EdgeS004G039082F00LogP0_exact hBridge19
theorem q11EdgeS004G039082F00LogP2_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F00LogP2 := by
  have hBridge1 : q11EdgeS004G039082F00LogP2 = N3.frac (678011658121134458343739465268839855480544481) (774609685501299369736593229200920343143413882081) := rfl
  have hBridge2 : q11EdgeS004G039082F00LogP1 = N3.frac (26038656995343182605809) (880119131425569779232241) := rfl
  have hBridge3 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt4 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge8 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge10 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge9.trans hBridge8
  have hInt11 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774609685501299369736593229200920343143413882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26038656995343182605809 : Int) * (26038656995343182605809 : Int) * (774609685501299369736593229200920343143413882081 : Int) = (678011658121134458343739465268839855480544481 : Int) * 880119131425569779232241 * 880119131425569779232241 := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogP1 * (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (678011658121134458343739465268839855480544481) (774609685501299369736593229200920343143413882081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774609685501299369736593229200920343143413882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774609685501299369736593229200920343143413882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678011658121134458343739465268839855480544481 : Int) * 774609685501299369736593229200920343143413882081 = (678011658121134458343739465268839855480544481 : Int) * 774609685501299369736593229200920343143413882081 := rfl
  have hBridge19 : (q11EdgeS004G039082F00LogP1 * (q11EdgeS004G039082F00LogY ^ 2)) = q11EdgeS004G039082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 1 q11EdgeS004G039082F00LogP1 q11EdgeS004G039082F00LogP2 q11EdgeS004G039082F00LogP1_exact hBridge19
theorem q11EdgeS004G039082F00LogP3_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F00LogP3 := by
  have hBridge1 : q11EdgeS004G039082F00LogP3 = N3.frac (17654513004660108128690639502169702730375621350933422819891713490129) (681748803597237373513361736746946372498531399441463944125712813487373521) := rfl
  have hBridge2 : q11EdgeS004G039082F00LogP2 = N3.frac (678011658121134458343739465268839855480544481) (774609685501299369736593229200920343143413882081) := rfl
  have hBridge3 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt4 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge8 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge10 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge9.trans hBridge8
  have hInt11 : (774609685501299369736593229200920343143413882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681748803597237373513361736746946372498531399441463944125712813487373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (678011658121134458343739465268839855480544481 : Int) * (26038656995343182605809 : Int) * (681748803597237373513361736746946372498531399441463944125712813487373521 : Int) = (17654513004660108128690639502169702730375621350933422819891713490129 : Int) * 774609685501299369736593229200920343143413882081 * 880119131425569779232241 := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogP2 * (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (17654513004660108128690639502169702730375621350933422819891713490129) (681748803597237373513361736746946372498531399441463944125712813487373521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681748803597237373513361736746946372498531399441463944125712813487373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681748803597237373513361736746946372498531399441463944125712813487373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17654513004660108128690639502169702730375621350933422819891713490129 : Int) * 681748803597237373513361736746946372498531399441463944125712813487373521 = (17654513004660108128690639502169702730375621350933422819891713490129 : Int) * 681748803597237373513361736746946372498531399441463944125712813487373521 := rfl
  have hBridge19 : (q11EdgeS004G039082F00LogP2 * (q11EdgeS004G039082F00LogY ^ 2)) = q11EdgeS004G039082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 2 q11EdgeS004G039082F00LogP2 q11EdgeS004G039082F00LogP3 q11EdgeS004G039082F00LogP2_exact hBridge19
theorem q11EdgeS004G039082F00LogP4_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F00LogP4 := by
  have hBridge1 : q11EdgeS004G039082F00LogP4 = N3.frac (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361) (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561) := rfl
  have hBridge2 : q11EdgeS004G039082F00LogP3 = N3.frac (17654513004660108128690639502169702730375621350933422819891713490129) (681748803597237373513361736746946372498531399441463944125712813487373521) := rfl
  have hBridge3 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt4 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge8 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge10 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge9.trans hBridge8
  have hInt11 : (681748803597237373513361736746946372498531399441463944125712813487373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17654513004660108128690639502169702730375621350933422819891713490129 : Int) * (26038656995343182605809 : Int) * (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 : Int) = (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361 : Int) * 681748803597237373513361736746946372498531399441463944125712813487373521 * 880119131425569779232241 := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogP3 * (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361) (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361 : Int) * 600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 = (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361 : Int) * 600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 := rfl
  have hBridge19 : (q11EdgeS004G039082F00LogP3 * (q11EdgeS004G039082F00LogY ^ 2)) = q11EdgeS004G039082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 3 q11EdgeS004G039082F00LogP3 q11EdgeS004G039082F00LogP4 q11EdgeS004G039082F00LogP3_exact hBridge19
theorem q11EdgeS004G039082F00LogP5_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F00LogP5 := by
  have hBridge1 : q11EdgeS004G039082F00LogP5 = N3.frac (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049) (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201) := rfl
  have hBridge2 : q11EdgeS004G039082F00LogP4 = N3.frac (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361) (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561) := rfl
  have hBridge3 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt4 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge8 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge10 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge9.trans hBridge8
  have hInt11 : (600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (459699808548170113899815014532150204056947000959295127761046819510085372417103508219559361 : Int) * (26038656995343182605809 : Int) * (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 : Int) = (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049 : Int) * 600020164872421919016023086587221020983580543825534389852050881037805240875919689139542972890561 * 880119131425569779232241 := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogP4 * (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049) (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049 : Int) * 528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 = (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049 : Int) * 528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 := rfl
  have hBridge19 : (q11EdgeS004G039082F00LogP4 * (q11EdgeS004G039082F00LogY ^ 2)) = q11EdgeS004G039082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 4 q11EdgeS004G039082F00LogP4 q11EdgeS004G039082F00LogP5 q11EdgeS004G039082F00LogP4_exact hBridge19
theorem q11EdgeS004G039082F00LogP6_exact : (q11EdgeS004G039082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F00LogP6 := by
  have hBridge1 : q11EdgeS004G039082F00LogP6 = N3.frac (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641) (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441) := rfl
  have hBridge2 : q11EdgeS004G039082F00LogP5 = N3.frac (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049) (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201) := rfl
  have hBridge3 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hInt4 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge8 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge10 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge9.trans hBridge8
  have hInt11 : (528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11969965635610731508934824390140354411108306914909075943962818980043700578940915120802425145911244226609738928049 : Int) * (26038656995343182605809 : Int) * (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 : Int) = (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641 : Int) * 528089226345343154329384056423623702005023405276476274605982453911600595120604331298992534512725573081986635523095777201 * 880119131425569779232241 := rfl
  have hBridge15 : (q11EdgeS004G039082F00LogP5 * (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641) (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641 : Int) * 464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 = (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641 : Int) * 464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 := rfl
  have hBridge19 : (q11EdgeS004G039082F00LogP5 * (q11EdgeS004G039082F00LogY ^ 2)) = q11EdgeS004G039082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00LogY ^ 2) 5 q11EdgeS004G039082F00LogP5 q11EdgeS004G039082F00LogP6 q11EdgeS004G039082F00LogP5_exact hBridge19
def q11EdgeS004G039082F00LogPositive : QI := ⟨((476082891925 : Rat) / 274877906944), ((1904331568225 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082F00LogPositive_exact : logPos q11EdgeS004G039082F00LogArgument q11EdgeS004G039082F00LogK = q11EdgeS004G039082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082F00LogArgument q11EdgeS004G039082F00LogK q11EdgeS004G039082F00LogDown q11EdgeS004G039082F00LogUp q11EdgeS004G039082F00LogY q11EdgeS004G039082F00LogH0 q11EdgeS004G039082F00LogP6 q11EdgeS004G039082F00LogPositive
    q11EdgeS004G039082F00LogDown_exact q11EdgeS004G039082F00LogUp_exact q11EdgeS004G039082F00LogY_exact q11EdgeS004G039082F00LogH0_exact q11EdgeS004G039082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F00LogDown = N3.frac (388390833191) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082F00LogUp = N3.frac (776781666383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082F00LogY = N3.frac (-161364980697) (938146647079) := rfl
  have hBridge7 : q11EdgeS004G039082F00LogH0 = N3.frac (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292) (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385) := rfl
  have hBridge8 : q11EdgeS004G039082F00LogP6 = N3.frac (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641) (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (388390833191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388390833190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (938146647079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938146647078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-161364980697 : Int) * 1 < (0 : Int) * 938146647079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161364980696 rfl
  have hBridge16 : q11EdgeS004G039082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082F00LogY) = N3.frac (161364980697) (938146647079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-161364980697) (938146647079))
  have hInt18 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-161364980697 : Int) * (205355757976180970601141476616399756969357900131430396268140894681760266189334239200063149999747535865513128050810778025292 : Int) * (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) = (-33137227921844246106831918860371423656995928775192719656807616306398555311623501255799370920890276679811841095919170431250795357788524 : Int) * 938146647079 * 203314352142957114416812861723095125271934011031443365723303244755966229121432667550112125787399345636564854676391874222385 := rfl
  have hBridge22 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0) = N3.frac (-33137227921844246106831918860371423656995928775192719656807616306398555311623501255799370920890276679811841095919170431250795357788524) (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33137227921844246106831918860371423656995928775192719656807616306398555311623501255799370920890276679811841095919170431250795357788524 : Int) * (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) = (-66274455843688492213663837720742847313991857550385439313615232612797110623247002511598741841780553359623682191838340862501590715577048 : Int) * 1 * 190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) = N3.frac (-66274455843688492213663837720742847313991857550385439313615232612797110623247002511598741841780553359623682191838340862501590715577048) (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (436033141310735975118875072896419091483278028939452623174253373456792915923738550777347415817540156011255728391604616492505222929750412703770454870693384839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161364980697 : Int) * (311681829431712879100465743909825664018738597626555016540038314769387106164906169935359642699149781414985531509488232655780042180436641 : Int) * (436033141310735975118875072896419091483278028939452623174253373456792915923738550777347415817540156011255728391604616492505222929750412703770454870693384839 : Int) = (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * 938146647079 * 464781431206264538355889017387602366082599708975911573199020727485550858076434646138333508079586846162834889442120087038564809850782094971937441 := rfl
  have hBridge32 : ((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) = N3.frac (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777) (436033141310735975118875072896419091483278028939452623174253373456792915923738550777347415817540156011255728391604616492505222929750412703770454870693384839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (938146647079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-161364980697 : Int) * (-161364980697 : Int) * (880119131425569779232241 : Int) = (26038656995343182605809 : Int) * 938146647079 * 938146647079 := rfl
  have hBridge37 : (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) = N3.frac (26038656995343182605809) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082F00LogY ^ 2) = (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogY) := pow_two q11EdgeS004G039082F00LogY
  have hBridge39 : (q11EdgeS004G039082F00LogY ^ 2) = N3.frac (26038656995343182605809) (880119131425569779232241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 880119131425569779232241 - (26038656995343182605809 : Int) * 1) * (880119131425569779232241 : Int) = (854080474430226596626432 : Int) * 1 * 880119131425569779232241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2)) = N3.frac (854080474430226596626432) (880119131425569779232241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (436033141310735975118875072896419091483278028939452623174253373456792915923738550777347415817540156011255728391604616492505222929750412703770454870693384839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (880119131425569779232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (423132936100104869915410906610902681956604827284800904562160878067809320211142034516595263357565692001262459273797999973436238920977572177817097423948873728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (854080474430226596626432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * 880119131425569779232241 * (423132936100104869915410906610902681956604827284800904562160878067809320211142034516595263357565692001262459273797999973436238920977572177817097423948873728 : Int) = (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * 436033141310735975118875072896419091483278028939452623174253373456792915923738550777347415817540156011255728391604616492505222929750412703770454870693384839 * (854080474430226596626432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))) = N3.frac (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777) (423132936100104869915410906610902681956604827284800904562160878067809320211142034516595263357565692001262459273797999973436238920977572177817097423948873728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (423132936100104869915410906610902681956604827284800904562160878067809320211142034516595263357565692001262459273797999973436238920977572177817097423948873728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * (211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 : Int) = (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * 1 * 423132936100104869915410906610902681956604827284800904562160878067809320211142034516595263357565692001262459273797999973436238920977572177817097423948873728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2)))) = N3.frac (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777) (211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G039082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G039082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((776781666383 : Int) * 549755813888 - (388390833191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G039082F00LogUp - q11EdgeS004G039082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (776781666382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (388390833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (776781666382 : Int) = (1 : Int) * 1099511627776 * (388390833191 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082F00LogUp - q11EdgeS004G039082F00LogDown) / q11EdgeS004G039082F00LogDown) = N3.frac (1) (776781666382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66274455843688492213663837720742847313991857550385439313615232612797110623247002511598741841780553359623682191838340862501590715577048 : Int) * 211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 - (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * 190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415) * (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) = (-28301859364154680429638872062902634459204349735012559215078944537769004484200855582416077861888677293125695784875342874734267904153449397834374686863144395513 : Int) * 190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 * 211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) = N3.frac (-28301859364154680429638872062902634459204349735012559215078944537769004484200855582416077861888677293125695784875342874734267904153449397834374686863144395513) (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28301859364154680429638872062902634459204349735012559215078944537769004484200855582416077861888677293125695784875342874734267904153449397834374686863144395513 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640) * (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 : Int) = (13453968057098622554722492788734186800898770250806734043095513009677607699254608358575093839003274790100978711627025725052821215447892261558126465046862923291209914411722839 : Int) * 81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogK : Rat) * L2.lo)) = N3.frac (13453968057098622554722492788734186800898770250806734043095513009677607699254608358575093839003274790100978711627025725052821215447892261558126465046862923291209914411722839) (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66274455843688492213663837720742847313991857550385439313615232612797110623247002511598741841780553359623682191838340862501590715577048 : Int) * 211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 + (50294532389853995215692949489718763583018961252297900258591798390402560392820773810435510481901121456340909638562853934848591551924004365996518777 : Int) * 190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415) * (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) = (-28301859325427890489451295746819063352120901776087959050809561338653319723590884079944082027853334222061832263492842453040870374320033902852891325045824937223 : Int) * 190738677765954315374221958690924550312034370550892391995195694724171007431227144998996576017949788896141947317987930379211178156663415 * 211566468050052434957705453305451340978302413642400452281080439033904660105571017258297631678782846000631229636898999986718119460488786088908548711974436864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) = N3.frac (-28301859325427890489451295746819063352120901776087959050809561338653319723590884079944082027853334222061832263492842453040870374320033902852891325045824937223) (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776781666382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28301859325427890489451295746819063352120901776087959050809561338653319723590884079944082027853334222061832263492842453040870374320033902852891325045824937223 : Int) * 776781666382 + (1 : Int) * 81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640) * (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) = (-28301859325323030792416152562593482127926011034891966191066325712767293778251963860087634852567812270469759015201126151689892700911849981129947461762026429703 : Int) * 81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 * 776781666382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogUp - q11EdgeS004G039082F00LogDown) / q11EdgeS004G039082F00LogDown)) = N3.frac (-28301859325323030792416152562593482127926011034891966191066325712767293778251963860087634852567812270469759015201126151689892700911849981129947461762026429703) (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28301859325323030792416152562593482127926011034891966191066325712767293778251963860087634852567812270469759015201126151689892700911849981129947461762026429703 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640) * (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 : Int) = (13453968060801897247016334987192568729691198124293099296815086804305625432669595887320039640904405423225260645818082063379762159496985294556124383469369495417854942884845481 : Int) * 81453090199270187458716599522598766276646429252324174128215969028053294140644841644444588196331395710243023410206114994886475992288182644229791254110158192640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogUp - q11EdgeS004G039082F00LogDown) / q11EdgeS004G039082F00LogDown)) + ((q11EdgeS004G039082F00LogK : Rat) * L2.hi)) = N3.frac (13453968060801897247016334987192568729691198124293099296815086804305625432669595887320039640904405423225260645818082063379762159496985294556124383469369495417854942884845481) (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1904331567700 : Int) * 7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 ≤ (13453968057098622554722492788734186800898770250806734043095513009677607699254608358575093839003274790100978711627025725052821215447892261558126465046862923291209914411722839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3844714028174419238046793522937989794279572005441740914442331159378201616291197491016940004594494510903679782830891883418253118276098447845519631847236267343020165445976064 rfl
  have hInt115 : (13453968057098622554722492788734186800898770250806734043095513009677607699254608358575093839003274790100978711627025725052821215447892261558126465046862923291209914411722839 : Int) * 1099511627776 < ((1904331567700 : Int)+1) * 7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3923257983322142523686890971328402558458467893652285091132464470891163135586095298866157472014868635901418122347761356297940652350750025153079540183227732656979834554023935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogK : Rat) * L2.lo))) = N3.frac (1904331567700) 1099511627776 := root129_rdn_cert (1904331567700 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1904331568225 : Int)-1) * 7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 < (13453968060801897247016334987192568729691198124293099296815086804305625432669595887320039640904405423225260645818082063379762159496985294556124383469369495417854942884845481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5220965029644015017850070845013290159614317139067935557654323381538036677684724573483640102584899558590441803993608138173138477897071230369412720909525545563964136547680255 rfl
  have hInt119 : (13453968060801897247016334987192568729691198124293099296815086804305625432669595887320039640904405423225260645818082063379762159496985294556124383469369495417854942884845481 : Int) * 1099511627776 ≤ (1904331568225 : Int) * 7767972011496561761733684494266392352738039899094026005574795630269364751877292789883097476609363146805097905178653239716193770626848472998599172030464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2547006981852546743883613649253102193123722760026090447920472248731328074192568216399457374024463588214656101185045101543055292729777242629186451120938454436035863452319744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogUp - q11EdgeS004G039082F00LogDown) / q11EdgeS004G039082F00LogDown)) + ((q11EdgeS004G039082F00LogK : Rat) * L2.hi))) = N3.frac (1904331568225) 1099511627776 := root129_rup_cert (1904331568225 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082F00LogPositive.lo = N3.frac (476082891925) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G039082F00LogPositive.hi = N3.frac (1904331568225) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1904331567700 : Int) * 274877906944 = (476082891925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogK : Rat) * L2.lo))) = q11EdgeS004G039082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1904331568225 : Int) * 1099511627776 = (1904331568225 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082F00LogY * q11EdgeS004G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F00LogY) * q11EdgeS004G039082F00LogP6) / ((1 : Rat) - (q11EdgeS004G039082F00LogY ^ 2))))) + ((q11EdgeS004G039082F00LogUp - q11EdgeS004G039082F00LogDown) / q11EdgeS004G039082F00LogDown)) + ((q11EdgeS004G039082F00LogK : Rat) * L2.hi))) = q11EdgeS004G039082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082F00LogValue : QI := ⟨((476082891925 : Rat) / 274877906944), ((1904331568225 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082F00LogValue_exact : logI q11EdgeS004G039082F00LogArgument = q11EdgeS004G039082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082F00LogArgument q11EdgeS004G039082F00LogK q11EdgeS004G039082F00LogPositive q11EdgeS004G039082F00LogValue q11EdgeS004G039082F00LogK_exact q11EdgeS004G039082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F00LogArgument = N3.frac (290849645924439427574750346556895261513973721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (290849645924439427574750346556895261513973721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290849645924439427574750346556895261513973720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F00LogPositive.lo = N3.frac (476082891925) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G039082F00LogPositive.hi = N3.frac (1904331568225) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082F00LogValue.lo = N3.frac (476082891925) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G039082F00LogValue.hi = N3.frac (1904331568225) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (476082891925 : Int) * 274877906944 = (476082891925 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G039082F00LogPositive.lo = q11EdgeS004G039082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1904331568225 : Int) * 1099511627776 = (1904331568225 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082F00LogPositive.hi = q11EdgeS004G039082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082F00AtanMagnitude : Rat := ((15292340010033961385061 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082F00AtanReduced : Rat := ((7549435935350000000000 : Rat) / 15292340010033961385061)
def q11EdgeS004G039082F00AtanRatio : Rat := ((-193468139333961385061 : Rat) / 38134115955417922770122)
def q11EdgeS004G039082F00AtanDown : Rat := ((-5578219489 : Rat) / 1099511627776)
def q11EdgeS004G039082F00AtanUp : Rat := ((-174319359 : Rat) / 34359738368)
def q11EdgeS004G039082F00AtanIndex : Nat := 2
theorem q11EdgeS004G039082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082F00AtanArgument = q11EdgeS004G039082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082F00AtanArgument = N3.frac (15292340010033961385061) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (15292340010033961385061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15292340010033961385061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082F00AtanMagnitude = N3.frac (15292340010033961385061) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15292340010033961385061 : Int) * 7549435935350000000000 = (15292340010033961385061 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082F00AtanArgument = q11EdgeS004G039082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082F00AtanMagnitude = q11EdgeS004G039082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G039082F00AtanMagnitude = N3.frac (15292340010033961385061) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (15292340010033961385061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7742904074683961385060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (15292340010033961385061 : Int) = (7549435935350000000000 : Int) * 1 * (15292340010033961385061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082F00AtanMagnitude) = N3.frac (7549435935350000000000) (15292340010033961385061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082F00AtanReduced = N3.frac (7549435935350000000000) (15292340010033961385061) := rfl
  have hInt14 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 15292340010033961385061 = (7549435935350000000000 : Int) * 15292340010033961385061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082F00AtanMagnitude) = q11EdgeS004G039082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082F00AtanIndex_exact : atIdx q11EdgeS004G039082F00AtanReduced = q11EdgeS004G039082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G039082F00AtanReduced = N3.frac (7549435935350000000000) (15292340010033961385061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (15292340010033961385061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15292340010033961385060 rfl
  have hInt12 : (1 : Int) * 15292340010033961385061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45103147472766038614939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (15292340010033961385061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15292340010033961385060 rfl
  have hInt24 : (3 : Int) * 15292340010033961385061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14518467452698115844817 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (15292340010033961385061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15292340010033961385060 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (7549435935350000000000 : Int) * 8 < (5 : Int) * 15292340010033961385061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16066212567369806925304 rfl
  have hBridge37 : q11EdgeS004G039082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G039082F00AtanIndex]
theorem q11EdgeS004G039082F00AtanRatio_exact : (q11EdgeS004G039082F00AtanReduced - (q11EdgeS004G039082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082F00AtanReduced * ((q11EdgeS004G039082F00AtanIndex : Rat) / 4)) = q11EdgeS004G039082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G039082F00AtanReduced = N3.frac (7549435935350000000000) (15292340010033961385061) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G039082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G039082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30584680020067922770122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 2 - (1 : Int) * 15292340010033961385061) * (30584680020067922770122 : Int) = (-193468139333961385061 : Int) * 15292340010033961385061 * 2 := rfl
  have hBridge16 : (q11EdgeS004G039082F00AtanReduced - ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-193468139333961385061) (30584680020067922770122) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (1 : Int) * (15292340010033961385061 : Int) = (3774717967675000000000 : Int) * 15292340010033961385061 * 2 := rfl
  have hBridge22 : (q11EdgeS004G039082F00AtanReduced * ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3774717967675000000000) (15292340010033961385061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15292340010033961385061 + (3774717967675000000000 : Int) * 1) * (15292340010033961385061 : Int) = (19067057977708961385061 : Int) * 1 * 15292340010033961385061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082F00AtanReduced * ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19067057977708961385061) (15292340010033961385061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30584680020067922770122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15292340010033961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38134115955417922770122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19067057977708961385061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-193468139333961385061 : Int) * 15292340010033961385061 * (38134115955417922770122 : Int) = (-193468139333961385061 : Int) * 30584680020067922770122 * (19067057977708961385061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F00AtanReduced - ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F00AtanReduced * ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-193468139333961385061) (38134115955417922770122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082F00AtanRatio = N3.frac (-193468139333961385061) (38134115955417922770122) := rfl
  have hInt35 : (38134115955417922770122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38134115955417922770122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-193468139333961385061 : Int) * 38134115955417922770122 = (-193468139333961385061 : Int) * 38134115955417922770122 := rfl
  have hBridge38 : ((q11EdgeS004G039082F00AtanReduced - ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F00AtanReduced * ((q11EdgeS004G039082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082F00AtanDown_exact : rdn q11EdgeS004G039082F00AtanRatio = q11EdgeS004G039082F00AtanDown := by
  have hBridge1 : q11EdgeS004G039082F00AtanRatio = N3.frac (-193468139333961385061) (38134115955417922770122) := rfl
  have hInt2 : 0 < (38134115955417922770122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-5578219489 : Int) * 38134115955417922770122 ≤ (-193468139333961385061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16420256969443768253322 rfl
  have hInt4 : (-193468139333961385061 : Int) * 1099511627776 < ((-5578219489 : Int)+1) * 38134115955417922770122 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21713858985974154516799 rfl
  have hBridge5 : (rdn q11EdgeS004G039082F00AtanRatio) = N3.frac (-5578219489) 1099511627776 := root129_rdn_cert (-5578219489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5578219489 : Int) * 1099511627776 = (-5578219489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082F00AtanRatio) = q11EdgeS004G039082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082F00AtanUp_exact : rup q11EdgeS004G039082F00AtanRatio = q11EdgeS004G039082F00AtanUp := by
  have hBridge1 : q11EdgeS004G039082F00AtanRatio = N3.frac (-193468139333961385061) (38134115955417922770122) := rfl
  have hInt2 : 0 < (38134115955417922770122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-5578219488 : Int)-1) * 38134115955417922770122 < (-193468139333961385061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16420256969443768253321 rfl
  have hInt4 : (-193468139333961385061 : Int) * 1099511627776 ≤ (-5578219488 : Int) * 38134115955417922770122 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21713858985974154516800 rfl
  have hBridge5 : (rup q11EdgeS004G039082F00AtanRatio) = N3.frac (-5578219488) 1099511627776 := root129_rup_cert (-5578219488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F00AtanUp = N3.frac (-174319359) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5578219488 : Int) * 34359738368 = (-174319359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082F00AtanRatio) = q11EdgeS004G039082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082F00AtanH0 : Rat := ((8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G039082F00AtanH1 : Rat := ((2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G039082F00AtanH2 : Rat := ((1224402505294660811565615919813785117687563579333090597349837501107590354693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G039082F00AtanH3 : Rat := ((144685765603117010852766841576918839684270625409215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G039082F00AtanH4 : Rat := ((13297903966966913786977847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G039082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F00AtanP1 : Rat := ((31116532667459421121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G039082F00AtanP2 : Rat := ((968238605245069317528223587180420896641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G039082F00AtanP3 : Rat := ((30128228190003546224963531170561010682700177269133633354561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G039082F00AtanP4 : Rat := ((937485996686917173323717478753082501299273619488426643813482242478742405082881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G039082F00AtanP5 : Rat := ((29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G039082F00AtanP6 : Rat := ((907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G039082F00AtanH6_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 6 0 = q11EdgeS004G039082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082F00AtanH5_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 5 1 = q11EdgeS004G039082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31116532667459421121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH6)) = q11EdgeS004G039082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F00AtanDown ^ 2) 5 0 q11EdgeS004G039082F00AtanH6 q11EdgeS004G039082F00AtanH5 q11EdgeS004G039082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_90880bc2c680158e : q11EdgeS004G039082F00AtanH4 = N3.frac (13297903966966913786977847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanH4_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 4 2 = q11EdgeS004G039082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH4 = N3.frac (13297903966966913786977847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90880bc2c680158e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31116532667459421121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-31116532667459421121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH5) = N3.frac (-31116532667459421121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-31116532667459421121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297903966966913786977847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH5)) = N3.frac (13297903966966913786977847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297903966966913786977847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297903966966913786977847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH5)) = q11EdgeS004G039082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F00AtanDown ^ 2) 4 1 q11EdgeS004G039082F00AtanH5 q11EdgeS004G039082F00AtanH4 q11EdgeS004G039082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec1bd239b03ddbee : q11EdgeS004G039082F00AtanH3 = N3.frac (144685765603117010852766841576918839684270625409215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanH3_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 3 3 = q11EdgeS004G039082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH3 = N3.frac (144685765603117010852766841576918839684270625409215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec1bd239b03ddbee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F00AtanH4 = N3.frac (13297903966966913786977847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90880bc2c680158e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-31116532667459421121 : Int) * (13297903966966913786977847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-413784663196864199708123141882751666670906487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH4) = N3.frac (-413784663196864199708123141882751666670906487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-413784663196864199708123141882751666670906487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685765603117010852766841576918839684270625409215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH4)) = N3.frac (144685765603117010852766841576918839684270625409215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685765603117010852766841576918839684270625409215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685765603117010852766841576918839684270625409215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH4)) = q11EdgeS004G039082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F00AtanDown ^ 2) 3 2 q11EdgeS004G039082F00AtanH4 q11EdgeS004G039082F00AtanH3 q11EdgeS004G039082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd96a33255154423 : q11EdgeS004G039082F00AtanH2 = N3.frac (1224402505294660811565615919813785117687563579333090597349837501107590354693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanH2_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 2 4 = q11EdgeS004G039082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH2 = N3.frac (1224402505294660811565615919813785117687563579333090597349837501107590354693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd96a33255154423
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F00AtanH3 = N3.frac (144685765603117010852766841576918839684270625409215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec1bd239b03ddbee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31116532667459421121 : Int) * (144685765603117010852766841576918839684270625409215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-4502119351905767121849640211482756176552240342668125687119277639030015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH3) = N3.frac (-4502119351905767121849640211482756176552240342668125687119277639030015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-4502119351905767121849640211482756176552240342668125687119277639030015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224402505294660811565615919813785117687563579333090597349837501107590354693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH3)) = N3.frac (1224402505294660811565615919813785117687563579333090597349837501107590354693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224402505294660811565615919813785117687563579333090597349837501107590354693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224402505294660811565615919813785117687563579333090597349837501107590354693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH3)) = q11EdgeS004G039082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F00AtanDown ^ 2) 2 3 q11EdgeS004G039082F00AtanH3 q11EdgeS004G039082F00AtanH2 q11EdgeS004G039082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4819f9fec653d483 : q11EdgeS004G039082F00AtanH1 = N3.frac (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanH1_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 1 5 = q11EdgeS004G039082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH1 = N3.frac (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4819f9fec653d483
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F00AtanH2 = N3.frac (1224402505294660811565615919813785117687563579333090597349837501107590354693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd96a33255154423
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31116532667459421121 : Int) * (1224402505294660811565615919813785117687563579333090597349837501107590354693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-38099160554120469975303900688225142202379806885978697033882743144985005927385539158592845670853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH2) = N3.frac (-38099160554120469975303900688225142202379806885978697033882743144985005927385539158592845670853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-38099160554120469975303900688225142202379806885978697033882743144985005927385539158592845670853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH2)) = N3.frac (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH2)) = q11EdgeS004G039082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F00AtanDown ^ 2) 1 4 q11EdgeS004G039082F00AtanH2 q11EdgeS004G039082F00AtanH1 q11EdgeS004G039082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5af3106bdcc0a6a3 : q11EdgeS004G039082F00AtanH0 = N3.frac (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanH0_exact : hsum (-q11EdgeS004G039082F00AtanDown ^ 2) 0 6 = q11EdgeS004G039082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge8 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (-31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F00AtanH0 = N3.frac (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5af3106bdcc0a6a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F00AtanH1 = N3.frac (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4819f9fec653d483
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31116532667459421121 : Int) * (2467026927328097024696274766725144467223921343515047970591799174291518798270712449737362617566074427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-76765323975706770372397399401893489662520338659343480484645283748163730677495090998710343035046378228044507013821772667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH1) = N3.frac (-76765323975706770372397399401893489662520338659343480484645283748163730677495090998710343035046378228044507013821772667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-76765323975706770372397399401893489662520338659343480484645283748163730677495090998710343035046378228044507013821772667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH1)) = N3.frac (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F00AtanDown ^ 2)) * q11EdgeS004G039082F00AtanH1)) = q11EdgeS004G039082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F00AtanDown ^ 2) 0 5 q11EdgeS004G039082F00AtanH1 q11EdgeS004G039082F00AtanH0 q11EdgeS004G039082F00AtanH1_exact hBridge33
theorem q11EdgeS004G039082F00AtanP0_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4824a3af8c24426a : q11EdgeS004G039082F00AtanP1 = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanP1_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP1 = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4824a3af8c24426a
  have hBridge2 : q11EdgeS004G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge10 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31116532667459421121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00AtanP0 * (q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31116532667459421121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (31116532667459421121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F00AtanP0 * (q11EdgeS004G039082F00AtanDown ^ 2)) = q11EdgeS004G039082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00AtanDown ^ 2) 0 q11EdgeS004G039082F00AtanP0 q11EdgeS004G039082F00AtanP1 q11EdgeS004G039082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97ea3f5884af687c : q11EdgeS004G039082F00AtanP2 = N3.frac (968238605245069317528223587180420896641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanP2_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP2 = N3.frac (968238605245069317528223587180420896641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97ea3f5884af687c
  have hBridge2 : q11EdgeS004G039082F00AtanP1 = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4824a3af8c24426a
  have hBridge3 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge10 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31116532667459421121 : Int) * (31116532667459421121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (968238605245069317528223587180420896641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00AtanP1 * (q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (968238605245069317528223587180420896641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (968238605245069317528223587180420896641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (968238605245069317528223587180420896641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F00AtanP1 * (q11EdgeS004G039082F00AtanDown ^ 2)) = q11EdgeS004G039082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00AtanDown ^ 2) 1 q11EdgeS004G039082F00AtanP1 q11EdgeS004G039082F00AtanP2 q11EdgeS004G039082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_193c06de17a0c620 : q11EdgeS004G039082F00AtanP3 = N3.frac (30128228190003546224963531170561010682700177269133633354561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanP3_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP3 = N3.frac (30128228190003546224963531170561010682700177269133633354561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_193c06de17a0c620
  have hBridge2 : q11EdgeS004G039082F00AtanP2 = N3.frac (968238605245069317528223587180420896641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97ea3f5884af687c
  have hBridge3 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge10 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (968238605245069317528223587180420896641 : Int) * (31116532667459421121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30128228190003546224963531170561010682700177269133633354561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00AtanP2 * (q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (30128228190003546224963531170561010682700177269133633354561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30128228190003546224963531170561010682700177269133633354561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30128228190003546224963531170561010682700177269133633354561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F00AtanP2 * (q11EdgeS004G039082F00AtanDown ^ 2)) = q11EdgeS004G039082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00AtanDown ^ 2) 2 q11EdgeS004G039082F00AtanP2 q11EdgeS004G039082F00AtanP3 q11EdgeS004G039082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3fd8dcdf24e83e5d : q11EdgeS004G039082F00AtanP4 = N3.frac (937485996686917173323717478753082501299273619488426643813482242478742405082881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanP4_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP4 = N3.frac (937485996686917173323717478753082501299273619488426643813482242478742405082881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fd8dcdf24e83e5d
  have hBridge2 : q11EdgeS004G039082F00AtanP3 = N3.frac (30128228190003546224963531170561010682700177269133633354561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_193c06de17a0c620
  have hBridge3 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge10 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30128228190003546224963531170561010682700177269133633354561 : Int) * (31116532667459421121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (937485996686917173323717478753082501299273619488426643813482242478742405082881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00AtanP3 * (q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (937485996686917173323717478753082501299273619488426643813482242478742405082881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (937485996686917173323717478753082501299273619488426643813482242478742405082881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (937485996686917173323717478753082501299273619488426643813482242478742405082881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F00AtanP3 * (q11EdgeS004G039082F00AtanDown ^ 2)) = q11EdgeS004G039082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00AtanDown ^ 2) 3 q11EdgeS004G039082F00AtanP3 q11EdgeS004G039082F00AtanP4 q11EdgeS004G039082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9184bbe224b306d4 : q11EdgeS004G039082F00AtanP5 = N3.frac (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanP5_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP5 = N3.frac (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9184bbe224b306d4
  have hBridge2 : q11EdgeS004G039082F00AtanP4 = N3.frac (937485996686917173323717478753082501299273619488426643813482242478742405082881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fd8dcdf24e83e5d
  have hBridge3 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge10 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (937485996686917173323717478753082501299273619488426643813482242478742405082881 : Int) * (31116532667459421121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00AtanP4 * (q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F00AtanP4 * (q11EdgeS004G039082F00AtanDown ^ 2)) = q11EdgeS004G039082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00AtanDown ^ 2) 4 q11EdgeS004G039082F00AtanP4 q11EdgeS004G039082F00AtanP5 q11EdgeS004G039082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a4b1d804c113333 : q11EdgeS004G039082F00AtanP6 = N3.frac (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanP6_exact : (q11EdgeS004G039082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G039082F00AtanP6 = N3.frac (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a4b1d804c113333
  have hBridge2 : q11EdgeS004G039082F00AtanP5 = N3.frac (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9184bbe224b306d4
  have hBridge3 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5578219489 : Int) * (-5578219489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31116532667459421121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F00AtanDown ^ 2) = (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanDown) := pow_two q11EdgeS004G039082F00AtanDown
  have hBridge10 : (q11EdgeS004G039082F00AtanDown ^ 2) = N3.frac (31116532667459421121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29171313641194212862770461667301703658600952369135351733406494068341260827592791133387040286929601 : Int) * (31116532667459421121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F00AtanP5 * (q11EdgeS004G039082F00AtanDown ^ 2)) = N3.frac (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F00AtanP5 * (q11EdgeS004G039082F00AtanDown ^ 2)) = q11EdgeS004G039082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F00AtanDown ^ 2) 5 q11EdgeS004G039082F00AtanP5 q11EdgeS004G039082F00AtanP6 q11EdgeS004G039082F00AtanP5_exact hBridge19
def q11EdgeS004G039082F00AtanSeries : QI := ⟨((-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521 : Rat) / (45045 * 2 ^ 520)), ((-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G039082F00AtanShifted : QI := ⟨((6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G039082F00AtanPositive : QI := ⟨((3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G039082F00AtanValue : QI := ⟨((1222901060521 : Rat) / 1099511627776), ((1222901060523 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2e447a4a714b3db2 : q11EdgeS004G039082F00AtanSeries.lo = N3.frac (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6d42ce19f06ae5b : q11EdgeS004G039082F00AtanSeries.hi = N3.frac (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanSeries_exact : atser q11EdgeS004G039082F00AtanRatio = q11EdgeS004G039082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082F00AtanRatio q11EdgeS004G039082F00AtanDown q11EdgeS004G039082F00AtanUp q11EdgeS004G039082F00AtanH0 q11EdgeS004G039082F00AtanP6 q11EdgeS004G039082F00AtanSeries
    q11EdgeS004G039082F00AtanDown_exact q11EdgeS004G039082F00AtanUp_exact q11EdgeS004G039082F00AtanH0_exact q11EdgeS004G039082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F00AtanDown = N3.frac (-5578219489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082F00AtanUp = N3.frac (-174319359) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G039082F00AtanH0 = N3.frac (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5af3106bdcc0a6a3
  have hBridge7 : q11EdgeS004G039082F00AtanP6 = N3.frac (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a4b1d804c113333
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5578219489 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5578219488 rfl
  have hBridge11 : q11EdgeS004G039082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-5578219489 : Int) * (8947419062247162556387387533591034251062768051814600128477750025129595846557677244300722438772642539547176446378556242775173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-49910667389277226306991186573673149414944851708918764251416489093048151301961488766730104084741163854132512888110625905131085473946597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanH0) = N3.frac (-49910667389277226306991186573673149414944851708918764251416489093048151301961488766730104084741163854132512888110625905131085473946597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G039082F00AtanDown) = N3.frac (5578219489) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5578219489) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5578219489 : Int) * (907710133868924359049828695645391372302489227651555465586174016961573477699315732935711861276709517221269225939502721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) = N3.frac (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) / (13 : Rat)) = N3.frac (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-49910667389277226306991186573673149414944851708918764251416489093048151301961488766730104084741163854132512888110625905131085473946597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanH0) - (((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) / (13 : Rat))) = N3.frac (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-49910667389277226306991186573673149414944851708918764251416489093048151301961488766730104084741163854132512888110625905131085473946597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5063406359110432831118587952160571586010200212898464399297264710360465737407829903426307088662205450755465121451678413250729569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-784397828254236494190536529201905178814804374066242776042707645653907511719613344058967175488567691116043862028795252256962945575066621795354776346403893123351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanH0) + (((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) / (13 : Rat))) = N3.frac (-784397828254236494190536529201905178814804374066242776042707645653907511719613344058967175488567691116043862028795252256962945575066621795354776346403893123351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-174319359 : Int) * 1099511627776 - (-5578219489 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G039082F00AtanUp - q11EdgeS004G039082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-784397828254236494190536529201905178814804374066242776042707645653907511719613344058967175488567691116043862028795252256962945575066621795354776346403893123351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanH0) + (((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F00AtanUp - q11EdgeS004G039082F00AtanDown)) = N3.frac (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G039082F00AtanSeries.lo = N3.frac (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e447a4a714b3db2
  have hBridge53 : q11EdgeS004G039082F00AtanSeries.hi = N3.frac (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6d42ce19f06ae5b
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanH0) - (((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) / (13 : Rat))) = q11EdgeS004G039082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G039082F00AtanDown * q11EdgeS004G039082F00AtanH0) + (((-q11EdgeS004G039082F00AtanDown) * q11EdgeS004G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F00AtanUp - q11EdgeS004G039082F00AtanDown)) = q11EdgeS004G039082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_95eb26ee2c84593e : q11EdgeS004G039082F00AtanShifted.lo = N3.frac (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddd86d85b2bd2ae3 : q11EdgeS004G039082F00AtanShifted.hi = N3.frac (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanShifted_exact : atanS q11EdgeS004G039082F00AtanReduced = q11EdgeS004G039082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082F00AtanReduced q11EdgeS004G039082F00AtanRatio q11EdgeS004G039082F00AtanIndex q11EdgeS004G039082F00AtanSeries q11EdgeS004G039082F00AtanShifted
    q11EdgeS004G039082F00AtanIndex_exact q11EdgeS004G039082F00AtanRatio_exact q11EdgeS004G039082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082F00AtanSeries.lo = N3.frac (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e447a4a714b3db2
  have hBridge9 : q11EdgeS004G039082F00AtanSeries.hi = N3.frac (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6d42ce19f06ae5b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-784397828254236494190536529236994584883439673585894590551180406744958199194999702346097219931365718676280123259539560381392029348801995087014907750231449036521 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G039082F00AtanSeries.lo) = N3.frac (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-784397828113617330741552659139321131598771197823797172706364020163456786473288474083830833130248502703548866187900848144599184246741167730881235534782052145431 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G039082F00AtanSeries.hi) = N3.frac (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082F00AtanShifted.lo = N3.frac (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95eb26ee2c84593e
  have hBridge21 : q11EdgeS004G039082F00AtanShifted.hi = N3.frac (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddd86d85b2bd2ae3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G039082F00AtanSeries.lo) = q11EdgeS004G039082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G039082F00AtanSeries.hi) = q11EdgeS004G039082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6e90372ea70af6c2 : q11EdgeS004G039082F00AtanPositive.lo = N3.frac (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f67c8a405137d73 : q11EdgeS004G039082F00AtanPositive.hi = N3.frac (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F00AtanPositive_exact : atanP q11EdgeS004G039082F00AtanMagnitude = q11EdgeS004G039082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082F00AtanMagnitude q11EdgeS004G039082F00AtanReduced q11EdgeS004G039082F00AtanShifted q11EdgeS004G039082F00AtanPositive
    q11EdgeS004G039082F00AtanReduced_exact q11EdgeS004G039082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F00AtanMagnitude = N3.frac (15292340010033961385061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (15292340010033961385061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7742904074683961385060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082F00AtanShifted.lo = N3.frac (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95eb26ee2c84593e
  have hBridge24 : q11EdgeS004G039082F00AtanShifted.hi = N3.frac (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddd86d85b2bd2ae3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1352334484314540331814518240833045196377550791505582636283696332132566207120464728471059974453250240918547533748572439426414339167346152709093774689301873011937791050882907781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F00AtanShifted.hi) = N3.frac (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6761672421559291170600263373335799682736300144307945520840634442804613890750181496099637642427957087198608716089126433348495779424818278901411146377591803051655326928743663463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F00AtanShifted.lo) = N3.frac (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082F00AtanPositive.lo = N3.frac (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e90372ea70af6c2
  have hBridge46 : q11EdgeS004G039082F00AtanPositive.hi = N3.frac (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f67c8a405137d73
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F00AtanShifted.hi) = q11EdgeS004G039082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F00AtanShifted.lo) = q11EdgeS004G039082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082F00AtanValue_exact : atanI q11EdgeS004G039082F00AtanArgument = q11EdgeS004G039082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082F00AtanArgument q11EdgeS004G039082F00AtanMagnitude q11EdgeS004G039082F00AtanPositive q11EdgeS004G039082F00AtanValue
    q11EdgeS004G039082F00AtanMagnitude_exact q11EdgeS004G039082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F00AtanArgument = N3.frac (15292340010033961385061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (15292340010033961385061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15292340010033961385061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F00AtanPositive.lo = N3.frac (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e90372ea70af6c2
  have hBridge10 : q11EdgeS004G039082F00AtanPositive.hi = N3.frac (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f67c8a405137d73
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1222901060521 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1123095369523083967830671182501340263924510547173567146900899820883244707715209324131458581147743418195241326465516368896080792888432965236349253449351115194081172486331826176 rfl
  have hInt13 : (3279940111377559054180075484740034495008335771280802675293860133201957223716475602050661215086727229378787831450998179455631503924600266372326979706421115816759192895546294651 : Int) * 1099511627776 < ((1222901060521 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1825902229130550242864211415370643812307462272106629921944597372634562229465761982362879445028663636981992487265002499076123033533755185365394417055917723205918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G039082F00AtanPositive.lo) = N3.frac (1222901060521) 1099511627776 := root129_rdn_cert (1222901060521 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1222901060523 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5615476944889134342927921728865573500317620200608512340962176345686592830088721403069073497329116975268987552868446900546973628905706066217210144323436679805000089241839992831 rfl
  have hInt17 : (16399700556901205759446430194495939629460504734570780638952947204350008190155657586346913478701454546950426560563136837441164281378176788204997721261577844856873184566034069657 : Int) * 1099511627776 ≤ (1222901060523 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9129511048379036710546491260494346880842243895792473003265309621902441855816135129402616633552918300617181515784147439314045503205234686791508208202907512194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G039082F00AtanPositive.hi) = N3.frac (1222901060523) 1099511627776 := root129_rup_cert (1222901060523 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082F00AtanValue.lo = N3.frac (1222901060521) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082F00AtanValue.hi = N3.frac (1222901060523) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1222901060521 : Int) * 1099511627776 = (1222901060521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082F00AtanPositive.lo) = q11EdgeS004G039082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1222901060523 : Int) * 1099511627776 = (1222901060523 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082F00AtanPositive.hi) = q11EdgeS004G039082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082F00 : EV := ⟨⟨((972860139995 : Rat) / 1099511627776), ((486430070279 : Rat) / 549755813888)⟩, ⟨((476082891925 : Rat) / 549755813888), ((1904331568225 : Rat) / 2199023255552)⟩, ⟨((1222901060521 : Rat) / 1099511627776), ((1222901060523 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082F00AtU_exact : edge q11EdgeS004G039082F00U q11EdgeS004G039082Y = q11EdgeS004G039082F00 := by
  refine q11Edge082_exact q11EdgeS004G039082F00U q11EdgeS004G039082Y q11EdgeS004G039082F00LogArgument q11EdgeS004G039082F00AtanArgument q11EdgeS004G039082F00LogValue q11EdgeS004G039082F00AtanValue q11EdgeS004G039082F00
    q11EdgeS004G039082F00LogArgument_exact q11EdgeS004G039082F00AtanArgument_exact q11EdgeS004G039082F00LogValue_exact q11EdgeS004G039082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F00U = N3.frac (15292340010033961385061) (7173642109874103445000) := rfl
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
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (15292340010033961385061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15292340010033961385061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082F00LogValue.lo = N3.frac (476082891925) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G039082F00LogValue.hi = N3.frac (1904331568225) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (476082891925 : Int) * (549755813888 : Int) = (476082891925 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) = N3.frac (476082891925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1904331568225 : Int) * (2199023255552 : Int) = (1904331568225 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) = N3.frac (1904331568225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082F00AtanValue.lo = N3.frac (1222901060521) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082F00AtanValue.hi = N3.frac (1222901060523) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((476082891925 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-73672921963 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) - (1 : Rat)) = N3.frac (-73672921963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15292340010033961385061 : Int) * (-73672921963 : Int) * (3943751456655067260620279644160000 : Int) = (-1126631372190894674101354446994743 : Int) * 7173642109874103445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) - (1 : Rat))) = N3.frac (-1126631372190894674101354446994743) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (1222901060521 : Int) * (12324223302047085189438373888 : Int) = (14425333143241972802058359375 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.lo) = N3.frac (14425333143241972802058359375) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1126631372190894674101354446994743 : Int) * 12324223302047085189438373888 + (14425333143241972802058359375 : Int) * 3943751456655067260620279644160000) * (3943751456655067260620279644160000 : Int) = (3489475233646536622557320553005257 : Int) * 3943751456655067260620279644160000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.lo)) = N3.frac (3489475233646536622557320553005257) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1904331568225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-294691687327 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) - (1 : Rat)) = N3.frac (-294691687327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15292340010033961385061 : Int) * (-294691687327 : Int) * (15775005826620269042481118576640000 : Int) = (-4506525480735100191137588060821947 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) - (1 : Rat))) = N3.frac (-4506525480735100191137588060821947) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (1222901060523 : Int) * (12324223302047085189438373888 : Int) = (14425333143265564789356328125 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.hi) = N3.frac (14425333143265564789356328125) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4506525480735100191137588060821947 : Int) * 12324223302047085189438373888 + (14425333143265564789356328125 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (13957900942644822739238511939178053 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.hi)) = N3.frac (13957900942644822739238511939178053) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3943751456655067260620279644160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (972860139995 : Int) * 3943751456655067260620279644160000 ≤ (3489475233646536622557320553005257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807496499610435946284228576018432 rfl
  have hInt80 : (3489475233646536622557320553005257 : Int) * 1099511627776 < ((972860139995 : Int)+1) * 3943751456655067260620279644160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136254957044631314336051068141567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.lo))) = N3.frac (972860139995) 1099511627776 := root129_rdn_cert (972860139995 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((972860140558 : Int)-1) * 15775005826620269042481118576640000 < (13957900942644822739238511939178053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10284951705778626465097184735920127 rfl
  have hInt84 : (13957900942644822739238511939178053 : Int) * 1099511627776 ≤ (972860140558 : Int) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5490054120841642577383933840719872 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.hi))) = N3.frac (972860140558) 1099511627776 := root129_rup_cert (972860140558 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082F00.g.lo = N3.frac (972860139995) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (972860139995 : Int) * 1099511627776 = (972860139995 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.lo))) = q11EdgeS004G039082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082F00.g.hi = N3.frac (486430070279) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (972860140558 : Int) * 549755813888 = (486430070279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F00AtanValue.hi))) = q11EdgeS004G039082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082F00.l.lo = N3.frac (476082891925) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (476082891925 : Int) * 549755813888 = (476082891925 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.lo) = q11EdgeS004G039082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082F00.l.hi = N3.frac (1904331568225) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1904331568225 : Int) * 2199023255552 = (1904331568225 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F00LogValue.hi) = q11EdgeS004G039082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082F00.a.lo = N3.frac (1222901060521) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1222901060521 : Int) * 1099511627776 = (1222901060521 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082F00AtanValue.lo = q11EdgeS004G039082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082F00.a.hi = N3.frac (1222901060523) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1222901060523 : Int) * 1099511627776 = (1222901060523 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082F00AtanValue.hi = q11EdgeS004G039082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082F00_exact : edge (q11EdgeS004G039082X + frequencyEdge 0) q11EdgeS004G039082Y = q11EdgeS004G039082F00 := by
  rw [q11EdgeS004G039082F00U_exact]
  exact q11EdgeS004G039082F00AtU_exact

end Li2Lean.P0.Q11Data
end
