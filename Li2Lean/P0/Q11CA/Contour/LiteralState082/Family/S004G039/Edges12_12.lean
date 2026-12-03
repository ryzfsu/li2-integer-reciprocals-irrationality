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
def q11EdgeS004G039082F03U : Rat := ((36813266339656271720061 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082F03LogArgument : Rat := ((1412210561536423403543771677223909823549843721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082F03AtanArgument : Rat := ((36813266339656271720061 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082F03U_exact : q11EdgeS004G039082X + frequencyEdge 3 = q11EdgeS004G039082F03U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 2 + (7 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (36813266339656271720061 : Int) * 7173642109874103445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G039082X + frequencyEdge 3) = N3.frac (36813266339656271720061) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082F03U = N3.frac (36813266339656271720061) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36813266339656271720061 : Int) * 7173642109874103445000 = (36813266339656271720061 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X + frequencyEdge 3) = q11EdgeS004G039082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082F03LogArgument_exact : q11EdgeS004G039082F03U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082F03LogArgument := by
  have hBridge1 : q11EdgeS004G039082F03U = N3.frac (36813266339656271720061) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36813266339656271720061 : Int) * (36813266339656271720061 : Int) * (51461141120558978443111987842560868025000000 : Int) = (1355216578594469474164149177223909823549843721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082F03U * q11EdgeS004G039082F03U) = N3.frac (1355216578594469474164149177223909823549843721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03U ^ 2) = (q11EdgeS004G039082F03U * q11EdgeS004G039082F03U) := pow_two q11EdgeS004G039082F03U
  have hBridge8 : (q11EdgeS004G039082F03U ^ 2) = N3.frac (1355216578594469474164149177223909823549843721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1355216578594469474164149177223909823549843721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (1412210561536423403543771677223909823549843721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082F03U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (1412210561536423403543771677223909823549843721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082F03LogArgument = N3.frac (1412210561536423403543771677223909823549843721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1412210561536423403543771677223909823549843721 : Int) * 51461141120558978443111987842560868025000000 = (1412210561536423403543771677223909823549843721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082F03U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082F03AtanArgument_exact : q11EdgeS004G039082F03U / q11EdgeS004G039082Y = q11EdgeS004G039082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G039082F03U = N3.frac (36813266339656271720061) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36813266339656271720061 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (36813266339656271720061 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082F03U / q11EdgeS004G039082Y) = N3.frac (36813266339656271720061) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082F03AtanArgument = N3.frac (36813266339656271720061) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36813266339656271720061 : Int) * 7549435935350000000000 = (36813266339656271720061 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082F03U / q11EdgeS004G039082Y) = q11EdgeS004G039082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082F03LogK : Int := 5
def q11EdgeS004G039082F03LogDown : Rat := ((942909239055 : Rat) / 1099511627776)
def q11EdgeS004G039082F03LogUp : Rat := ((58931827441 : Rat) / 68719476736)
def q11EdgeS004G039082F03LogY : Rat := ((-156602388721 : Rat) / 2042420866831)
theorem q11EdgeS004G039082F03LogK_exact : logRed q11EdgeS004G039082F03LogArgument = q11EdgeS004G039082F03LogK := by
  have hBridge1 : q11EdgeS004G039082F03LogArgument = N3.frac (1412210561536423403543771677223909823549843721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18297086799325747059263513215776289832106681 : Int) * 1412210561536423403543771677223909823549843721 + (-502113607679670173809209026520643053580217030 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082F03LogArgument.num = (1412210561536423403543771677223909823549843721 : Int) ∧ q11EdgeS004G039082F03LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (18297086799325747059263513215776289832106681) (-502113607679670173809209026520643053580217030) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1412210561536423403543771677223909823549843721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1412210561536423403543771677223909823549843721 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1412210561536423403543771677223909823549843721 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (823378257928943655089791805480973888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1412210561536423403543771677223909823549843721 : Int) * 1 * (823378257928943655089791805480973888400000000 : Int) = (1412210561536423403543771677223909823549843721 : Int) * 51461141120558978443111987842560868025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082F03LogArgument / pow2z (4 : Int)) = N3.frac (1412210561536423403543771677223909823549843721) (823378257928943655089791805480973888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (823378257928943655089791805480973888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823378257928943655089791805480973888399999999 rfl
  have hInt41 : (4 : Int) * 823378257928943655089791805480973888400000000 < (1412210561536423403543771677223909823549843721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943118652893495590272147809747833917049531162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 145 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G039082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1412210561536423403543771677223909823549843721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082F03LogArgument (4) he hBridge42
theorem q11EdgeS004G039082F03LogDown_exact : rdn (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK) = q11EdgeS004G039082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogArgument = N3.frac (1412210561536423403543771677223909823549843721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1646756515857887310179583610961947776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1412210561536423403543771677223909823549843721 : Int) * 1 * (1646756515857887310179583610961947776800000000 : Int) = (1412210561536423403543771677223909823549843721 : Int) * 51461141120558978443111987842560868025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK) = N3.frac (1412210561536423403543771677223909823549843721) (1646756515857887310179583610961947776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1646756515857887310179583610961947776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (942909239055 : Int) * 1646756515857887310179583610961947776800000000 ≤ (1412210561536423403543771677223909823549843721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948347782182585682067420135188625423122794496 rfl
  have hInt18 : (1412210561536423403543771677223909823549843721 : Int) * 1099511627776 < ((942909239055 : Int)+1) * 1646756515857887310179583610961947776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698408733675301628112163475773322353677205503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK)) = N3.frac (942909239055) 1099511627776 := root129_rdn_cert (942909239055 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F03LogDown = N3.frac (942909239055) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942909239055 : Int) * 1099511627776 = (942909239055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK)) = q11EdgeS004G039082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F03LogUp_exact : rup (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK) = q11EdgeS004G039082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogArgument = N3.frac (1412210561536423403543771677223909823549843721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1646756515857887310179583610961947776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1412210561536423403543771677223909823549843721 : Int) * 1 * (1646756515857887310179583610961947776800000000 : Int) = (1412210561536423403543771677223909823549843721 : Int) * 51461141120558978443111987842560868025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK) = N3.frac (1412210561536423403543771677223909823549843721) (1646756515857887310179583610961947776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1646756515857887310179583610961947776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((942909239056 : Int)-1) * 1646756515857887310179583610961947776800000000 < (1412210561536423403543771677223909823549843721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948347782182585682067420135188625423122794495 rfl
  have hInt18 : (1412210561536423403543771677223909823549843721 : Int) * 1099511627776 ≤ (942909239056 : Int) * 1646756515857887310179583610961947776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698408733675301628112163475773322353677205504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK)) = N3.frac (942909239056) 1099511627776 := root129_rup_cert (942909239056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F03LogUp = N3.frac (58931827441) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942909239056 : Int) * 68719476736 = (58931827441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082F03LogArgument / pow2z q11EdgeS004G039082F03LogK)) = q11EdgeS004G039082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F03LogY_exact : logCoordinate q11EdgeS004G039082F03LogDown = q11EdgeS004G039082F03LogY := by
  have hBridge1 : q11EdgeS004G039082F03LogDown = N3.frac (942909239055) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((942909239055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-156602388721 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082F03LogDown - (1 : Rat)) = N3.frac (-156602388721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((942909239055 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2042420866831 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082F03LogDown + (1 : Rat)) = N3.frac (2042420866831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-156602388721 : Int) * 1099511627776 * (2042420866831 : Int) = (-156602388721 : Int) * 1099511627776 * (2042420866831 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082F03LogDown - (1 : Rat)) / (q11EdgeS004G039082F03LogDown + (1 : Rat))) = N3.frac (-156602388721) (2042420866831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082F03LogDown = ((q11EdgeS004G039082F03LogDown - (1 : Rat)) / (q11EdgeS004G039082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082F03LogDown = N3.frac (-156602388721) (2042420866831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt23 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-156602388721 : Int) * 2042420866831 = (-156602388721 : Int) * 2042420866831 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082F03LogDown = q11EdgeS004G039082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082F03LogH0 : Rat := ((4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788 : Rat) / 4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465)
def q11EdgeS004G039082F03LogH1 : Rat := ((350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803 : Rat) / 1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065)
def q11EdgeS004G039082F03LogH2 : Rat := ((50516462650047278670320838740163556872290088366916948232486226142733765976928 : Rat) / 251521243938580477909646413609396695973508299063480420016698922785906728826665)
def q11EdgeS004G039082F03LogH3 : Rat := ((1730640970633518178946269832560847652665863349459759 : Rat) / 12059080384764185579473576917656985125101270810273653)
def q11EdgeS004G039082F03LogH4 : Rat := ((46107031743311736487950740 : Rat) / 412976816729402650162273539)
def q11EdgeS004G039082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F03LogP1 : Rat := ((24524308153123188015841 : Rat) / 4171482997266693435982561)
def q11EdgeS004G039082F03LogP2 : Rat := ((601441690389344473131497834190592842466937281 : Rat) / 17401270396485116276296647788826818362339496118721)
def q11EdgeS004G039082F03LogP3 : Rat := ((14749941351243592815227402160555926956489682535858950280290581468321 : Rat) / 72589103589777915702639657607329493787448282558003007219826528942541624481)
def q11EdgeS004G039082F03LogP4 : Rat := ((361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961 : Rat) / 302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841)
def q11EdgeS004G039082F03LogP5 : Rat := ((8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201 : Rat) / 1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801)
def q11EdgeS004G039082F03LogP6 : Rat := ((217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041 : Rat) / 5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361)
theorem q11EdgeS004G039082F03LogH6_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 6 0 = q11EdgeS004G039082F03LogH6 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082F03LogH5_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 5 1 = q11EdgeS004G039082F03LogH5 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24524308153123188015841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4171482997266693435982561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH6)) = q11EdgeS004G039082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 5 0 q11EdgeS004G039082F03LogH6 q11EdgeS004G039082F03LogH5 q11EdgeS004G039082F03LogH6_exact hBridge32
theorem q11EdgeS004G039082F03LogH4_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 4 2 = q11EdgeS004G039082F03LogH4 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH4 = N3.frac (46107031743311736487950740) (412976816729402650162273539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45886312969933627795808171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24524308153123188015841 : Int) * (1 : Int) * (45886312969933627795808171 : Int) = (24524308153123188015841 : Int) * 4171482997266693435982561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH5) = N3.frac (24524308153123188015841) (45886312969933627795808171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45886312969933627795808171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (412976816729402650162273539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45886312969933627795808171 + (24524308153123188015841 : Int) * 9) * (412976816729402650162273539 : Int) = (46107031743311736487950740 : Int) * 9 * 45886312969933627795808171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH5)) = N3.frac (46107031743311736487950740) (412976816729402650162273539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (412976816729402650162273539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412976816729402650162273539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46107031743311736487950740 : Int) * 412976816729402650162273539 = (46107031743311736487950740 : Int) * 412976816729402650162273539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH5)) = q11EdgeS004G039082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 4 1 q11EdgeS004G039082F03LogH5 q11EdgeS004G039082F03LogH4 q11EdgeS004G039082F03LogH5_exact hBridge32
theorem q11EdgeS004G039082F03LogH3_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 3 3 = q11EdgeS004G039082F03LogH3 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH3 = N3.frac (1730640970633518178946269832560847652665863349459759) (12059080384764185579473576917656985125101270810273653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F03LogH4 = N3.frac (46107031743311736487950740) (412976816729402650162273539) := rfl
  have hInt19 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412976816729402650162273539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1722725769252026511353368131093855017871610115753379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24524308153123188015841 : Int) * (46107031743311736487950740 : Int) * (1722725769252026511353368131093855017871610115753379 : Int) = (1130743054498809656128814495284662113464747672340 : Int) * 4171482997266693435982561 * 412976816729402650162273539 := rfl
  have hBridge23 : ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH4) = N3.frac (1130743054498809656128814495284662113464747672340) (1722725769252026511353368131093855017871610115753379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1722725769252026511353368131093855017871610115753379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12059080384764185579473576917656985125101270810273653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1722725769252026511353368131093855017871610115753379 + (1130743054498809656128814495284662113464747672340 : Int) * 7) * (12059080384764185579473576917656985125101270810273653 : Int) = (1730640970633518178946269832560847652665863349459759 : Int) * 7 * 1722725769252026511353368131093855017871610115753379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH4)) = N3.frac (1730640970633518178946269832560847652665863349459759) (12059080384764185579473576917656985125101270810273653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12059080384764185579473576917656985125101270810273653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12059080384764185579473576917656985125101270810273653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1730640970633518178946269832560847652665863349459759 : Int) * 12059080384764185579473576917656985125101270810273653 = (1730640970633518178946269832560847652665863349459759 : Int) * 12059080384764185579473576917656985125101270810273653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH4)) = q11EdgeS004G039082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 3 2 q11EdgeS004G039082F03LogH4 q11EdgeS004G039082F03LogH3 q11EdgeS004G039082F03LogH4_exact hBridge32
theorem q11EdgeS004G039082F03LogH2_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 2 4 = q11EdgeS004G039082F03LogH2 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH2 = N3.frac (50516462650047278670320838740163556872290088366916948232486226142733765976928) (251521243938580477909646413609396695973508299063480420016698922785906728826665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F03LogH3 = N3.frac (1730640970633518178946269832560847652665863349459759) (12059080384764185579473576917656985125101270810273653) := rfl
  have hInt19 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12059080384764185579473576917656985125101270810273653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50304248787716095581929282721879339194701659812696084003339784557181345765333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24524308153123188015841 : Int) * (1730640970633518178946269832560847652665863349459759 : Int) * (50304248787716095581929282721879339194701659812696084003339784557181345765333 : Int) = (42442772466236617678311203656843535517685710844172845829288317110484042319 : Int) * 4171482997266693435982561 * 12059080384764185579473576917656985125101270810273653 := rfl
  have hBridge23 : ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH3) = N3.frac (42442772466236617678311203656843535517685710844172845829288317110484042319) (50304248787716095581929282721879339194701659812696084003339784557181345765333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50304248787716095581929282721879339194701659812696084003339784557181345765333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251521243938580477909646413609396695973508299063480420016698922785906728826665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50304248787716095581929282721879339194701659812696084003339784557181345765333 + (42442772466236617678311203656843535517685710844172845829288317110484042319 : Int) * 5) * (251521243938580477909646413609396695973508299063480420016698922785906728826665 : Int) = (50516462650047278670320838740163556872290088366916948232486226142733765976928 : Int) * 5 * 50304248787716095581929282721879339194701659812696084003339784557181345765333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH3)) = N3.frac (50516462650047278670320838740163556872290088366916948232486226142733765976928) (251521243938580477909646413609396695973508299063480420016698922785906728826665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251521243938580477909646413609396695973508299063480420016698922785906728826665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251521243938580477909646413609396695973508299063480420016698922785906728826665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50516462650047278670320838740163556872290088366916948232486226142733765976928 : Int) * 251521243938580477909646413609396695973508299063480420016698922785906728826665 = (50516462650047278670320838740163556872290088366916948232486226142733765976928 : Int) * 251521243938580477909646413609396695973508299063480420016698922785906728826665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH3)) = q11EdgeS004G039082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 2 3 q11EdgeS004G039082F03LogH3 q11EdgeS004G039082F03LogH2 q11EdgeS004G039082F03LogH3_exact hBridge32
theorem q11EdgeS004G039082F03LogH1_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 1 5 = q11EdgeS004G039082F03LogH1 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH1 = N3.frac (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803) (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F03LogH2 = N3.frac (50516462650047278670320838740163556872290088366916948232486226142733765976928) (251521243938580477909646413609396695973508299063480420016698922785906728826665) := rfl
  have hInt19 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (251521243938580477909646413609396695973508299063480420016698922785906728826665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24524308153123188015841 : Int) * (50516462650047278670320838740163556872290088366916948232486226142733765976928 : Int) * (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) = (1238881296835497484931177653645429791255858668644786344831531950091642328833254755784195393304516448 : Int) * 4171482997266693435982561 * 251521243938580477909646413609396695973508299063480420016698922785906728826665 := rfl
  have hBridge23 : ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH2) = N3.frac (1238881296835497484931177653645429791255858668644786344831531950091642328833254755784195393304516448) (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 + (1238881296835497484931177653645429791255858668644786344831531950091642328833254755784195393304516448 : Int) * 3) * (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) = (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803 : Int) * 3 * 1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH2)) = N3.frac (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803) (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803 : Int) * 1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 = (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803 : Int) * 1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH2)) = q11EdgeS004G039082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 1 4 q11EdgeS004G039082F03LogH2 q11EdgeS004G039082F03LogH1 q11EdgeS004G039082F03LogH2_exact hBridge32
theorem q11EdgeS004G039082F03LogH0_exact : hsum (q11EdgeS004G039082F03LogY ^ 2) 0 6 = q11EdgeS004G039082F03LogH0 := by
  have hBridge1 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt2 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge6 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge8 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F03LogH0 = N3.frac (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788) (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F03LogH1 = N3.frac (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803) (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065) := rfl
  have hInt19 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24524308153123188015841 : Int) * (350977745477221111046535190419254933563845550305640659682415257475169765188474505784732565335615112803 : Int) * (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) = (8607486384971808821491947713132601452510821903580675280373683513606511128237792210547364562754065173579139904856454965912323 : Int) * 4171482997266693435982561 * 1049216592541156840684812038296828511317769074910987620012751176575234368578923753086845109826931789065 := rfl
  have hBridge23 : ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH1) = N3.frac (8607486384971808821491947713132601452510821903580675280373683513606511128237792210547364562754065173579139904856454965912323) (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 + (8607486384971808821491947713132601452510821903580675280373683513606511128237792210547364562754065173579139904856454965912323 : Int) * 1) * (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) = (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788 : Int) * 1 * 4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH1)) = N3.frac (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788) (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788 : Int) * 4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 = (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788 : Int) * 4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F03LogY ^ 2) * q11EdgeS004G039082F03LogH1)) = q11EdgeS004G039082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 0 5 q11EdgeS004G039082F03LogH1 q11EdgeS004G039082F03LogH0 q11EdgeS004G039082F03LogH1_exact hBridge32
theorem q11EdgeS004G039082F03LogP0_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F03LogP0 := by
  have hBridge1 : q11EdgeS004G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082F03LogP1_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F03LogP1 := by
  have hBridge1 : q11EdgeS004G039082F03LogP1 = N3.frac (24524308153123188015841) (4171482997266693435982561) := rfl
  have hBridge2 : q11EdgeS004G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt4 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge8 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge10 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24524308153123188015841 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 1 * 4171482997266693435982561 := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogP0 * (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24524308153123188015841 : Int) * 4171482997266693435982561 = (24524308153123188015841 : Int) * 4171482997266693435982561 := rfl
  have hBridge19 : (q11EdgeS004G039082F03LogP0 * (q11EdgeS004G039082F03LogY ^ 2)) = q11EdgeS004G039082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 0 q11EdgeS004G039082F03LogP0 q11EdgeS004G039082F03LogP1 q11EdgeS004G039082F03LogP0_exact hBridge19
theorem q11EdgeS004G039082F03LogP2_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F03LogP2 := by
  have hBridge1 : q11EdgeS004G039082F03LogP2 = N3.frac (601441690389344473131497834190592842466937281) (17401270396485116276296647788826818362339496118721) := rfl
  have hBridge2 : q11EdgeS004G039082F03LogP1 = N3.frac (24524308153123188015841) (4171482997266693435982561) := rfl
  have hBridge3 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt4 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge8 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge10 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge9.trans hBridge8
  have hInt11 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17401270396485116276296647788826818362339496118721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24524308153123188015841 : Int) * (24524308153123188015841 : Int) * (17401270396485116276296647788826818362339496118721 : Int) = (601441690389344473131497834190592842466937281 : Int) * 4171482997266693435982561 * 4171482997266693435982561 := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogP1 * (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (601441690389344473131497834190592842466937281) (17401270396485116276296647788826818362339496118721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17401270396485116276296647788826818362339496118721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17401270396485116276296647788826818362339496118721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601441690389344473131497834190592842466937281 : Int) * 17401270396485116276296647788826818362339496118721 = (601441690389344473131497834190592842466937281 : Int) * 17401270396485116276296647788826818362339496118721 := rfl
  have hBridge19 : (q11EdgeS004G039082F03LogP1 * (q11EdgeS004G039082F03LogY ^ 2)) = q11EdgeS004G039082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 1 q11EdgeS004G039082F03LogP1 q11EdgeS004G039082F03LogP2 q11EdgeS004G039082F03LogP1_exact hBridge19
theorem q11EdgeS004G039082F03LogP3_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F03LogP3 := by
  have hBridge1 : q11EdgeS004G039082F03LogP3 = N3.frac (14749941351243592815227402160555926956489682535858950280290581468321) (72589103589777915702639657607329493787448282558003007219826528942541624481) := rfl
  have hBridge2 : q11EdgeS004G039082F03LogP2 = N3.frac (601441690389344473131497834190592842466937281) (17401270396485116276296647788826818362339496118721) := rfl
  have hBridge3 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt4 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge8 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge10 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge9.trans hBridge8
  have hInt11 : (17401270396485116276296647788826818362339496118721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72589103589777915702639657607329493787448282558003007219826528942541624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601441690389344473131497834190592842466937281 : Int) * (24524308153123188015841 : Int) * (72589103589777915702639657607329493787448282558003007219826528942541624481 : Int) = (14749941351243592815227402160555926956489682535858950280290581468321 : Int) * 17401270396485116276296647788826818362339496118721 * 4171482997266693435982561 := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogP2 * (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (14749941351243592815227402160555926956489682535858950280290581468321) (72589103589777915702639657607329493787448282558003007219826528942541624481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72589103589777915702639657607329493787448282558003007219826528942541624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72589103589777915702639657607329493787448282558003007219826528942541624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14749941351243592815227402160555926956489682535858950280290581468321 : Int) * 72589103589777915702639657607329493787448282558003007219826528942541624481 = (14749941351243592815227402160555926956489682535858950280290581468321 : Int) * 72589103589777915702639657607329493787448282558003007219826528942541624481 := rfl
  have hBridge19 : (q11EdgeS004G039082F03LogP2 * (q11EdgeS004G039082F03LogY ^ 2)) = q11EdgeS004G039082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 2 q11EdgeS004G039082F03LogP2 q11EdgeS004G039082F03LogP3 q11EdgeS004G039082F03LogP2_exact hBridge19
theorem q11EdgeS004G039082F03LogP4_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F03LogP4 := by
  have hBridge1 : q11EdgeS004G039082F03LogP4 = N3.frac (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961) (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841) := rfl
  have hBridge2 : q11EdgeS004G039082F03LogP3 = N3.frac (14749941351243592815227402160555926956489682535858950280290581468321) (72589103589777915702639657607329493787448282558003007219826528942541624481) := rfl
  have hBridge3 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt4 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge8 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge10 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge9.trans hBridge8
  have hInt11 : (72589103589777915702639657607329493787448282558003007219826528942541624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14749941351243592815227402160555926956489682535858950280290581468321 : Int) * (24524308153123188015841 : Int) * (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 : Int) = (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961 : Int) * 72589103589777915702639657607329493787448282558003007219826528942541624481 * 4171482997266693435982561 := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogP3 * (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961) (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961 : Int) * 302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 = (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961 : Int) * 302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 := rfl
  have hBridge19 : (q11EdgeS004G039082F03LogP3 * (q11EdgeS004G039082F03LogY ^ 2)) = q11EdgeS004G039082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 3 q11EdgeS004G039082F03LogP3 q11EdgeS004G039082F03LogP4 q11EdgeS004G039082F03LogP3_exact hBridge19
theorem q11EdgeS004G039082F03LogP5_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F03LogP5 := by
  have hBridge1 : q11EdgeS004G039082F03LogP5 = N3.frac (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201) (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801) := rfl
  have hBridge2 : q11EdgeS004G039082F03LogP4 = N3.frac (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961) (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841) := rfl
  have hBridge3 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt4 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge8 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge10 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge9.trans hBridge8
  have hInt11 : (302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361732106938392095976324418011903521474884238829829859146932395730325479061115628387672961 : Int) * (24524308153123188015841 : Int) * (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 : Int) = (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201 : Int) * 302804211411589275810912565165029873396181551200862227997907987467600106371983767124630623326675841 * 4171482997266693435982561 := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogP4 * (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201) (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201 : Int) * 1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 = (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201 : Int) * 1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 := rfl
  have hBridge19 : (q11EdgeS004G039082F03LogP4 * (q11EdgeS004G039082F03LogY ^ 2)) = q11EdgeS004G039082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 4 q11EdgeS004G039082F03LogP4 q11EdgeS004G039082F03LogP5 q11EdgeS004G039082F03LogP4_exact hBridge19
theorem q11EdgeS004G039082F03LogP6_exact : (q11EdgeS004G039082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F03LogP6 := by
  have hBridge1 : q11EdgeS004G039082F03LogP6 = N3.frac (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041) (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361) := rfl
  have hBridge2 : q11EdgeS004G039082F03LogP5 = N3.frac (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201) (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801) := rfl
  have hBridge3 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hInt4 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge8 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge10 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge9.trans hBridge8
  have hInt11 : (1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8871229659435638208582656371152506227522919599795607317576566085540970642193932206422192867986904359008795375201 : Int) * (24524308153123188015841 : Int) * (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 : Int) = (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041 : Int) * 1263142619404193928364111704183533868787803205314241407040222384967568577721645335369266591848410403513101974054285776008801 * 4171482997266693435982561 := rfl
  have hBridge15 : (q11EdgeS004G039082F03LogP5 * (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041) (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041 : Int) * 5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 = (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041 : Int) * 5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 := rfl
  have hBridge19 : (q11EdgeS004G039082F03LogP5 * (q11EdgeS004G039082F03LogY ^ 2)) = q11EdgeS004G039082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03LogY ^ 2) 5 q11EdgeS004G039082F03LogP5 q11EdgeS004G039082F03LogP6 q11EdgeS004G039082F03LogP5_exact hBridge19
def q11EdgeS004G039082F03LogPositive : QI := ⟨((3641675473059 : Rat) / 1099511627776), ((3641675473061 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082F03LogPositive_exact : logPos q11EdgeS004G039082F03LogArgument q11EdgeS004G039082F03LogK = q11EdgeS004G039082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082F03LogArgument q11EdgeS004G039082F03LogK q11EdgeS004G039082F03LogDown q11EdgeS004G039082F03LogUp q11EdgeS004G039082F03LogY q11EdgeS004G039082F03LogH0 q11EdgeS004G039082F03LogP6 q11EdgeS004G039082F03LogPositive
    q11EdgeS004G039082F03LogDown_exact q11EdgeS004G039082F03LogUp_exact q11EdgeS004G039082F03LogY_exact q11EdgeS004G039082F03LogH0_exact q11EdgeS004G039082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F03LogDown = N3.frac (942909239055) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082F03LogUp = N3.frac (58931827441) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G039082F03LogY = N3.frac (-156602388721) (2042420866831) := rfl
  have hBridge7 : q11EdgeS004G039082F03LogH0 = N3.frac (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788) (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465) := rfl
  have hBridge8 : q11EdgeS004G039082F03LogP6 = N3.frac (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041) (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (942909239055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942909239054 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2042420866831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042420866830 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-156602388721 : Int) * 1 < (0 : Int) * 2042420866831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156602388720 rfl
  have hBridge16 : q11EdgeS004G039082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082F03LogY) = N3.frac (156602388721) (2042420866831) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156602388721) (2042420866831))
  have hInt18 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-156602388721 : Int) * (4385396662620503770603139002709077456802248928317427150674744247426231632933738879265056105317496113346477480002956668836407788 : Int) * (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) = (-686763592855472221988838986725043219965443872299371391128565736072701329952875961606577202996804841464691742479495524482438399173647759148 : Int) * 2042420866831 * 4376789176235531961781647054995944855349738106413846475394370563912625121805501087054508740754742048172898340098100213870495465 := rfl
  have hBridge22 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0) = N3.frac (-686763592855472221988838986725043219965443872299371391128565736072701329952875961606577202996804841464691742479495524482438399173647759148) (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-686763592855472221988838986725043219965443872299371391128565736072701329952875961606577202996804841464691742479495524482438399173647759148 : Int) * (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) = (-1373527185710944443977677973450086439930887744598742782257131472145402659905751923213154405993609682929383484958991048964876798347295518296 : Int) * 1 * 8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) = N3.frac (-1373527185710944443977677973450086439930887744598742782257131472145402659905751923213154405993609682929383484958991048964876798347295518296) (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10761879016483640128040296432602901681693996093387559835246270768509178041940225284320884949767569228302381422780980255670801487389859992063811631387421176214991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156602388721 : Int) * (217560769865125664677317660652211627617231004648213854241879630507975559276566301869614165576148508445826167414708705749491588326559041 : Int) * (10761879016483640128040296432602901681693996093387559835246270768509178041940225284320884949767569228302381422780980255670801487389859992063811631387421176214991 : Int) = (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * 2042420866831 * 5269177959967509087966444806436278372581730550030593816000921774470557160551057689744027521891897062909371473050399477051719232660777815282418519361 := rfl
  have hBridge32 : ((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) = N3.frac (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561) (10761879016483640128040296432602901681693996093387559835246270768509178041940225284320884949767569228302381422780980255670801487389859992063811631387421176214991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2042420866831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-156602388721 : Int) * (-156602388721 : Int) * (4171482997266693435982561 : Int) = (24524308153123188015841 : Int) * 2042420866831 * 2042420866831 := rfl
  have hBridge37 : (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) = N3.frac (24524308153123188015841) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082F03LogY ^ 2) = (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogY) := pow_two q11EdgeS004G039082F03LogY
  have hBridge39 : (q11EdgeS004G039082F03LogY ^ 2) = N3.frac (24524308153123188015841) (4171482997266693435982561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4171482997266693435982561 - (24524308153123188015841 : Int) * 1) * (4171482997266693435982561 : Int) = (4146958689113570247966720 : Int) * 1 * 4171482997266693435982561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2)) = N3.frac (4146958689113570247966720) (4171482997266693435982561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10761879016483640128040296432602901681693996093387559835246270768509178041940225284320884949767569228302381422780980255670801487389859992063811631387421176214991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4171482997266693435982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10698609517967210832486886307226029608431112214417031022200087511134532035193323941563270446194638301939116677375447491558540320587674074251686739469020765880320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4146958689113570247966720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * 4171482997266693435982561 * (10698609517967210832486886307226029608431112214417031022200087511134532035193323941563270446194638301939116677375447491558540320587674074251686739469020765880320 : Int) = (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * 10761879016483640128040296432602901681693996093387559835246270768509178041940225284320884949767569228302381422780980255670801487389859992063811631387421176214991 * (4146958689113570247966720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))) = N3.frac (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561) (10698609517967210832486886307226029608431112214417031022200087511134532035193323941563270446194638301939116677375447491558540320587674074251686739469020765880320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10698609517967210832486886307226029608431112214417031022200087511134532035193323941563270446194638301939116677375447491558540320587674074251686739469020765880320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * (5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 : Int) = (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * 1 * 10698609517967210832486886307226029608431112214417031022200087511134532035193323941563270446194638301939116677375447491558540320587674074251686739469020765880320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2)))) = N3.frac (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561) (5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G039082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G039082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G039082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((58931827441 : Int) * 1099511627776 - (942909239055 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G039082F03LogUp - q11EdgeS004G039082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (942909239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (942909239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (942909239055 : Int) = (1 : Int) * 1099511627776 * (942909239055 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082F03LogUp - q11EdgeS004G039082F03LogDown) / q11EdgeS004G039082F03LogDown) = N3.frac (1) (942909239055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35305411409291795747206724813845897707822670307576202373260288786743955716137969007158792472442306396399085035338976722143183057939324445030566240247768527405056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1373527185710944443977677973450086439930887744598742782257131472145402659905751923213154405993609682929383484958991048964876798347295518296 : Int) * 5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 - (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * 8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415) * (35305411409291795747206724813845897707822670307576202373260288786743955716137969007158792472442306396399085035338976722143183057939324445030566240247768527405056 : Int) = (-5424724283350424415462819747669883349071505466434661792126175433579616515937415898614699825540835075275278833535940252493267462312395016870323941224398707301597 : Int) * 8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 * 5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) = N3.frac (-5424724283350424415462819747669883349071505466434661792126175433579616515937415898614699825540835075275278833535940252493267462312395016870323941224398707301597) (35305411409291795747206724813845897707822670307576202373260288786743955716137969007158792472442306396399085035338976722143183057939324445030566240247768527405056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35305411409291795747206724813845897707822670307576202373260288786743955716137969007158792472442306396399085035338976722143183057939324445030566240247768527405056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5424724283350424415462819747669883349071505466434661792126175433579616515937415898614699825540835075275278833535940252493267462312395016870323941224398707301597 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 35305411409291795747206724813845897707822670307576202373260288786743955716137969007158792472442306396399085035338976722143183057939324445030566240247768527405056) * (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 : Int) = (11151743660063480688042710700382502803937702030297346657968700737477451856265330476734160292313543183965077343431009260782773542658121785907289733777358882914304252130364668851 : Int) * 35305411409291795747206724813845897707822670307576202373260288786743955716137969007158792472442306396399085035338976722143183057939324445030566240247768527405056 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogK : Rat) * L2.lo)) = N3.frac (11151743660063480688042710700382502803937702030297346657968700737477451856265330476734160292313543183965077343431009260782773542658121785907289733777358882914304252130364668851) (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1373527185710944443977677973450086439930887744598742782257131472145402659905751923213154405993609682929383484958991048964876798347295518296 : Int) * 5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 + (34070536252858432081310799325056011696469708787572943860324468654501839224596213551514746615844065645657621039471836350764689363235504827038976561 : Int) * 8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415) * (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 : Int) = (-27123621416749873421921410081832050232602073635401341959850897353603301164755882371684675777609775403099748459347087859477732170362824614853646162803408964054959 : Int) * 8939245543263513614804477541211716020653287010970600839095924439724054088222738490006182534839166511203095387544802884389683837200754421415 * 5349304758983605416243443153613014804215556107208515511100043755567266017596661970781635223097319150969558338687723745779270160293837037125843369734510382940160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) = N3.frac (-27123621416749873421921410081832050232602073635401341959850897353603301164755882371684675777609775403099748459347087859477732170362824614853646162803408964054959) (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (942909239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27123621416749873421921410081832050232602073635401341959850897353603301164755882371684675777609775403099748459347087859477732170362824614853646162803408964054959 : Int) * 942909239055 + (1 : Int) * 176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280) * (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 : Int) = (-27123621416562658099666876381147806252539008340062089524872664917445679996357244362031272906981145573248609529802477909959842955590551067879501414666547331231663 : Int) * 176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 * 942909239055 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogUp - q11EdgeS004G039082F03LogDown) / q11EdgeS004G039082F03LogDown)) = N3.frac (-27123621416562658099666876381147806252539008340062089524872664917445679996357244362031272906981145573248609529802477909959842955590551067879501414666547331231663) (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27123621416562658099666876381147806252539008340062089524872664917445679996357244362031272906981145573248609529802477909959842955590551067879501414666547331231663 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280) * (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 : Int) = (11151743660067094426646872108662568443176034532900064379496826100028984747398855225549903263993735731349468259295730196841132144835835150213276097529798940981665819742177150029 : Int) * 176527057046458978736033624069229488539113351537881011866301443933719778580689845035793962362211531981995425176694883610715915289696622225152831201238842637025280 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogUp - q11EdgeS004G039082F03LogDown) / q11EdgeS004G039082F03LogDown)) + ((q11EdgeS004G039082F03LogK : Rat) * L2.hi)) = N3.frac (11151743660067094426646872108662568443176034532900064379496826100028984747398855225549903263993735731349468259295730196841132144835835150213276097529798940981665819742177150029) (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3641675473059 : Int) * 3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 ≤ (11151743660063480688042710700382502803937702030297346657968700737477451856265330476734160292313543183965077343431009260782773542658121785907289733777358882914304252130364668851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597039205729164182832270187255622131986488968196080617857451737031577098789150597304286762761518742693914359711063710698212691049286442773481364499040023975572804842213605376 rfl
  have hInt115 : (11151743660063480688042710700382502803937702030297346657968700737477451856265330476734160292313543183965077343431009260782773542658121785907289733777358882914304252130364668851 : Int) * 1099511627776 < ((3641675473059 : Int)+1) * 3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769947203390613091033117234719122446167375921671339805007489744248173316644539379116954279608543741703886566052922564225415453972087729916964176906424961624427195157786394623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogK : Rat) * L2.lo))) = N3.frac (3641675473059) 1099511627776 := root129_rdn_cert (3641675473059 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3641675473061 : Int)-1) * 3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 < (11151743660067094426646872108662568443176034532900064379496826100028984747398855225549903263993735731349468259295730196841132144835835150213276097529798940981665819742177150029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3203400411627867054422378256345824306474542717159655739818592069977021018134543707803023192107123335022892451459357446924224163652275620787647560606252900782594870538355605503 rfl
  have hInt119 : (11151743660067094426646872108662568443176034532900064379496826100028984747398855225549903263993735731349468259295730196841132144835835150213276097529798940981665819742177150029 : Int) * 1099511627776 ≤ (3641675473061 : Int) * 3366986409119777273865387421974744578153864889867420422864941481279750415433689976421241042370062484397800925763986274923628145021374172690445541405464985600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163585997491910219443009165628920271679322172707764683046349411302729397299146268618217850262939149374908474304628827999403981369098551902797980799212084817405129461644394496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogUp - q11EdgeS004G039082F03LogDown) / q11EdgeS004G039082F03LogDown)) + ((q11EdgeS004G039082F03LogK : Rat) * L2.hi))) = N3.frac (3641675473061) 1099511627776 := root129_rup_cert (3641675473061 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082F03LogPositive.lo = N3.frac (3641675473059) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082F03LogPositive.hi = N3.frac (3641675473061) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3641675473059 : Int) * 1099511627776 = (3641675473059 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogK : Rat) * L2.lo))) = q11EdgeS004G039082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3641675473061 : Int) * 1099511627776 = (3641675473061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082F03LogY * q11EdgeS004G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F03LogY) * q11EdgeS004G039082F03LogP6) / ((1 : Rat) - (q11EdgeS004G039082F03LogY ^ 2))))) + ((q11EdgeS004G039082F03LogUp - q11EdgeS004G039082F03LogDown) / q11EdgeS004G039082F03LogDown)) + ((q11EdgeS004G039082F03LogK : Rat) * L2.hi))) = q11EdgeS004G039082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082F03LogValue : QI := ⟨((3641675473059 : Rat) / 1099511627776), ((3641675473061 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082F03LogValue_exact : logI q11EdgeS004G039082F03LogArgument = q11EdgeS004G039082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082F03LogArgument q11EdgeS004G039082F03LogK q11EdgeS004G039082F03LogPositive q11EdgeS004G039082F03LogValue q11EdgeS004G039082F03LogK_exact q11EdgeS004G039082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F03LogArgument = N3.frac (1412210561536423403543771677223909823549843721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (1412210561536423403543771677223909823549843721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412210561536423403543771677223909823549843720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F03LogPositive.lo = N3.frac (3641675473059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082F03LogPositive.hi = N3.frac (3641675473061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082F03LogValue.lo = N3.frac (3641675473059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082F03LogValue.hi = N3.frac (3641675473061) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3641675473059 : Int) * 1099511627776 = (3641675473059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082F03LogPositive.lo = q11EdgeS004G039082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3641675473061 : Int) * 1099511627776 = (3641675473061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082F03LogPositive.hi = q11EdgeS004G039082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082F03AtanMagnitude : Rat := ((36813266339656271720061 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082F03AtanReduced : Rat := ((7549435935350000000000 : Rat) / 36813266339656271720061)
def q11EdgeS004G039082F03AtanRatio : Rat := ((-6615522598256271720061 : Rat) / 154802501293975086880244)
def q11EdgeS004G039082F03AtanDown : Rat := ((-46987897223 : Rat) / 1099511627776)
def q11EdgeS004G039082F03AtanUp : Rat := ((-23493948611 : Rat) / 549755813888)
def q11EdgeS004G039082F03AtanIndex : Nat := 1
theorem q11EdgeS004G039082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082F03AtanArgument = q11EdgeS004G039082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082F03AtanArgument = N3.frac (36813266339656271720061) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (36813266339656271720061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36813266339656271720061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082F03AtanMagnitude = N3.frac (36813266339656271720061) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36813266339656271720061 : Int) * 7549435935350000000000 = (36813266339656271720061 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082F03AtanArgument = q11EdgeS004G039082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082F03AtanMagnitude = q11EdgeS004G039082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G039082F03AtanMagnitude = N3.frac (36813266339656271720061) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (36813266339656271720061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29263830404306271720060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (36813266339656271720061 : Int) = (7549435935350000000000 : Int) * 1 * (36813266339656271720061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082F03AtanMagnitude) = N3.frac (7549435935350000000000) (36813266339656271720061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082F03AtanReduced = N3.frac (7549435935350000000000) (36813266339656271720061) := rfl
  have hInt14 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 36813266339656271720061 = (7549435935350000000000 : Int) * 36813266339656271720061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082F03AtanMagnitude) = q11EdgeS004G039082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082F03AtanIndex_exact : atIdx q11EdgeS004G039082F03AtanReduced = q11EdgeS004G039082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G039082F03AtanReduced = N3.frac (7549435935350000000000) (36813266339656271720061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (36813266339656271720061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36813266339656271720060 rfl
  have hInt12 : (1 : Int) * 36813266339656271720061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23582221143143728279939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (36813266339656271720061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36813266339656271720060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7549435935350000000000 : Int) * 8 < (3 : Int) * 36813266339656271720061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50044311536168815160182 rfl
  have hBridge25 : q11EdgeS004G039082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G039082F03AtanIndex]
theorem q11EdgeS004G039082F03AtanRatio_exact : (q11EdgeS004G039082F03AtanReduced - (q11EdgeS004G039082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082F03AtanReduced * ((q11EdgeS004G039082F03AtanIndex : Rat) / 4)) = q11EdgeS004G039082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G039082F03AtanReduced = N3.frac (7549435935350000000000) (36813266339656271720061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G039082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G039082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147253065358625086880244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (1 : Int) * 36813266339656271720061) * (147253065358625086880244 : Int) = (-6615522598256271720061 : Int) * 36813266339656271720061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082F03AtanReduced - ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6615522598256271720061) (147253065358625086880244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (1 : Int) * (36813266339656271720061 : Int) = (1887358983837500000000 : Int) * 36813266339656271720061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082F03AtanReduced * ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1887358983837500000000) (36813266339656271720061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 36813266339656271720061 + (1887358983837500000000 : Int) * 1) * (36813266339656271720061 : Int) = (38700625323493771720061 : Int) * 1 * 36813266339656271720061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082F03AtanReduced * ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (38700625323493771720061) (36813266339656271720061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (147253065358625086880244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36813266339656271720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154802501293975086880244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38700625323493771720061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6615522598256271720061 : Int) * 36813266339656271720061 * (154802501293975086880244 : Int) = (-6615522598256271720061 : Int) * 147253065358625086880244 * (38700625323493771720061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F03AtanReduced - ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F03AtanReduced * ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6615522598256271720061) (154802501293975086880244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082F03AtanRatio = N3.frac (-6615522598256271720061) (154802501293975086880244) := rfl
  have hInt35 : (154802501293975086880244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (154802501293975086880244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6615522598256271720061 : Int) * 154802501293975086880244 = (-6615522598256271720061 : Int) * 154802501293975086880244 := rfl
  have hBridge38 : ((q11EdgeS004G039082F03AtanReduced - ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F03AtanReduced * ((q11EdgeS004G039082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082F03AtanDown_exact : rdn q11EdgeS004G039082F03AtanRatio = q11EdgeS004G039082F03AtanDown := by
  have hBridge1 : q11EdgeS004G039082F03AtanRatio = N3.frac (-6615522598256271720061) (154802501293975086880244) := rfl
  have hInt2 : 0 < (154802501293975086880244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46987897223 : Int) * 154802501293975086880244 ≤ (-6615522598256271720061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66959673326175277148076 rfl
  have hInt4 : (-6615522598256271720061 : Int) * 1099511627776 < ((-46987897223 : Int)+1) * 154802501293975086880244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87842827967799809732167 rfl
  have hBridge5 : (rdn q11EdgeS004G039082F03AtanRatio) = N3.frac (-46987897223) 1099511627776 := root129_rdn_cert (-46987897223 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46987897223 : Int) * 1099511627776 = (-46987897223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082F03AtanRatio) = q11EdgeS004G039082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082F03AtanUp_exact : rup q11EdgeS004G039082F03AtanRatio = q11EdgeS004G039082F03AtanUp := by
  have hBridge1 : q11EdgeS004G039082F03AtanRatio = N3.frac (-6615522598256271720061) (154802501293975086880244) := rfl
  have hInt2 : 0 < (154802501293975086880244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46987897222 : Int)-1) * 154802501293975086880244 < (-6615522598256271720061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66959673326175277148075 rfl
  have hInt4 : (-6615522598256271720061 : Int) * 1099511627776 ≤ (-46987897222 : Int) * 154802501293975086880244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87842827967799809732168 rfl
  have hBridge5 : (rup q11EdgeS004G039082F03AtanRatio) = N3.frac (-46987897222) 1099511627776 := root129_rup_cert (-46987897222 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F03AtanUp = N3.frac (-23493948611) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46987897222 : Int) * 549755813888 = (-23493948611 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082F03AtanRatio) = q11EdgeS004G039082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082F03AtanH0 : Rat := ((8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G039082F03AtanH1 : Rat := ((2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G039082F03AtanH2 : Rat := ((1222830017998550919423311956259943965085148855169297003748644602710953963413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G039082F03AtanH3 : Rat := ((144483445267844868046714459351397743533810027979999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G039082F03AtanH4 : Rat := ((13278313253391968021762375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G039082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F03AtanP1 : Rat := ((2207862485439211111729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G039082F03AtanP2 : Rat := ((4874656754609810698356111573796224121369441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G039082F03AtanP3 : Rat := ((10762571777895855266341564016694217909292279030570003407537273489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G039082F03AtanP4 : Rat := ((23762278475263052195178021048596235164754445935134122642436437948731924312109208652481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G039082F03AtanP5 : Rat := ((52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G039082F03AtanP6 : Rat := ((115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G039082F03AtanH6_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 6 0 = q11EdgeS004G039082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082F03AtanH5_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 5 1 = q11EdgeS004G039082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2207862485439211111729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH6)) = q11EdgeS004G039082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F03AtanDown ^ 2) 5 0 q11EdgeS004G039082F03AtanH6 q11EdgeS004G039082F03AtanH5 q11EdgeS004G039082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c8afdde932c2a33 : q11EdgeS004G039082F03AtanH4 = N3.frac (13278313253391968021762375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanH4_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 4 2 = q11EdgeS004G039082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH4 = N3.frac (13278313253391968021762375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c8afdde932c2a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2207862485439211111729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2207862485439211111729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH5) = N3.frac (-2207862485439211111729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2207862485439211111729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278313253391968021762375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH5)) = N3.frac (13278313253391968021762375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278313253391968021762375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278313253391968021762375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH5)) = q11EdgeS004G039082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F03AtanDown ^ 2) 4 1 q11EdgeS004G039082F03AtanH5 q11EdgeS004G039082F03AtanH4 q11EdgeS004G039082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_accf5872ae7b109a : q11EdgeS004G039082F03AtanH3 = N3.frac (144483445267844868046714459351397743533810027979999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanH3_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 3 3 = q11EdgeS004G039082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH3 = N3.frac (144483445267844868046714459351397743533810027979999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_accf5872ae7b109a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F03AtanH4 = N3.frac (13278313253391968021762375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c8afdde932c2a33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2207862485439211111729 : Int) * (13278313253391968021762375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29316689702074407921477012502039344589613396375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH4) = N3.frac (-29316689702074407921477012502039344589613396375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29316689702074407921477012502039344589613396375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144483445267844868046714459351397743533810027979999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH4)) = N3.frac (144483445267844868046714459351397743533810027979999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144483445267844868046714459351397743533810027979999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144483445267844868046714459351397743533810027979999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH4)) = q11EdgeS004G039082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F03AtanDown ^ 2) 3 2 q11EdgeS004G039082F03AtanH4 q11EdgeS004G039082F03AtanH3 q11EdgeS004G039082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b044a340ed75767 : q11EdgeS004G039082F03AtanH2 = N3.frac (1222830017998550919423311956259943965085148855169297003748644602710953963413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanH2_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 2 4 = q11EdgeS004G039082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH2 = N3.frac (1222830017998550919423311956259943965085148855169297003748644602710953963413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b044a340ed75767
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F03AtanH3 = N3.frac (144483445267844868046714459351397743533810027979999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_accf5872ae7b109a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2207862485439211111729 : Int) * (144483445267844868046714459351397743533810027979999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-318999578573884195582642350979713276659497073101386845925698956966308271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH3) = N3.frac (-318999578573884195582642350979713276659497073101386845925698956966308271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-318999578573884195582642350979713276659497073101386845925698956966308271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222830017998550919423311956259943965085148855169297003748644602710953963413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH3)) = N3.frac (1222830017998550919423311956259943965085148855169297003748644602710953963413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222830017998550919423311956259943965085148855169297003748644602710953963413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222830017998550919423311956259943965085148855169297003748644602710953963413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH3)) = q11EdgeS004G039082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F03AtanDown ^ 2) 2 3 q11EdgeS004G039082F03AtanH3 q11EdgeS004G039082F03AtanH2 q11EdgeS004G039082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3d59a9478c79b5c2 : q11EdgeS004G039082F03AtanH1 = N3.frac (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanH1_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 1 5 = q11EdgeS004G039082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH1 = N3.frac (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d59a9478c79b5c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F03AtanH2 = N3.frac (1222830017998550919423311956259943965085148855169297003748644602710953963413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b044a340ed75767
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2207862485439211111729 : Int) * (1222830017998550919423311956259943965085148855169297003748644602710953963413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2699840522807955891017724931509219132581757797785281767225895333447075430815218878821762521171077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH2) = N3.frac (-2699840522807955891017724931509219132581757797785281767225895333447075430815218878821762521171077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2699840522807955891017724931509219132581757797785281767225895333447075430815218878821762521171077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH2)) = N3.frac (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH2)) = q11EdgeS004G039082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F03AtanDown ^ 2) 1 4 q11EdgeS004G039082F03AtanH2 q11EdgeS004G039082F03AtanH1 q11EdgeS004G039082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3cdcab0e41ff73f2 : q11EdgeS004G039082F03AtanH0 = N3.frac (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanH0_exact : hsum (-q11EdgeS004G039082F03AtanDown ^ 2) 0 6 = q11EdgeS004G039082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge8 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (-2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F03AtanH0 = N3.frac (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cdcab0e41ff73f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F03AtanH1 = N3.frac (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d59a9478c79b5c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2207862485439211111729 : Int) * (2464365185965843189275232345694323473233541965524148667521607161701216707845824616397699447890574203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5440979444516410242027841651499505842324423208437375745713931505685884224727600995618910477801599705618503054639798126987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH1) = N3.frac (-5440979444516410242027841651499505842324423208437375745713931505685884224727600995618910477801599705618503054639798126987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5440979444516410242027841651499505842324423208437375745713931505685884224727600995618910477801599705618503054639798126987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH1)) = N3.frac (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F03AtanDown ^ 2)) * q11EdgeS004G039082F03AtanH1)) = q11EdgeS004G039082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F03AtanDown ^ 2) 0 5 q11EdgeS004G039082F03AtanH1 q11EdgeS004G039082F03AtanH0 q11EdgeS004G039082F03AtanH1_exact hBridge33
theorem q11EdgeS004G039082F03AtanP0_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b54a5bd8a0308a29 : q11EdgeS004G039082F03AtanP1 = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanP1_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP1 = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b54a5bd8a0308a29
  have hBridge2 : q11EdgeS004G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge10 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2207862485439211111729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03AtanP0 * (q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2207862485439211111729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2207862485439211111729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F03AtanP0 * (q11EdgeS004G039082F03AtanDown ^ 2)) = q11EdgeS004G039082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03AtanDown ^ 2) 0 q11EdgeS004G039082F03AtanP0 q11EdgeS004G039082F03AtanP1 q11EdgeS004G039082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19b9f777f631059d : q11EdgeS004G039082F03AtanP2 = N3.frac (4874656754609810698356111573796224121369441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanP2_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP2 = N3.frac (4874656754609810698356111573796224121369441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19b9f777f631059d
  have hBridge2 : q11EdgeS004G039082F03AtanP1 = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b54a5bd8a0308a29
  have hBridge3 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge10 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2207862485439211111729 : Int) * (2207862485439211111729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4874656754609810698356111573796224121369441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03AtanP1 * (q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (4874656754609810698356111573796224121369441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4874656754609810698356111573796224121369441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4874656754609810698356111573796224121369441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F03AtanP1 * (q11EdgeS004G039082F03AtanDown ^ 2)) = q11EdgeS004G039082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03AtanDown ^ 2) 1 q11EdgeS004G039082F03AtanP1 q11EdgeS004G039082F03AtanP2 q11EdgeS004G039082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96e2748e5d29381c : q11EdgeS004G039082F03AtanP3 = N3.frac (10762571777895855266341564016694217909292279030570003407537273489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanP3_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP3 = N3.frac (10762571777895855266341564016694217909292279030570003407537273489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96e2748e5d29381c
  have hBridge2 : q11EdgeS004G039082F03AtanP2 = N3.frac (4874656754609810698356111573796224121369441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19b9f777f631059d
  have hBridge3 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge10 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4874656754609810698356111573796224121369441 : Int) * (2207862485439211111729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10762571777895855266341564016694217909292279030570003407537273489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03AtanP2 * (q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (10762571777895855266341564016694217909292279030570003407537273489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10762571777895855266341564016694217909292279030570003407537273489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10762571777895855266341564016694217909292279030570003407537273489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F03AtanP2 * (q11EdgeS004G039082F03AtanDown ^ 2)) = q11EdgeS004G039082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03AtanDown ^ 2) 2 q11EdgeS004G039082F03AtanP2 q11EdgeS004G039082F03AtanP3 q11EdgeS004G039082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9f44a444e8c07ceb : q11EdgeS004G039082F03AtanP4 = N3.frac (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanP4_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP4 = N3.frac (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f44a444e8c07ceb
  have hBridge2 : q11EdgeS004G039082F03AtanP3 = N3.frac (10762571777895855266341564016694217909292279030570003407537273489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96e2748e5d29381c
  have hBridge3 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge10 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10762571777895855266341564016694217909292279030570003407537273489 : Int) * (2207862485439211111729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03AtanP3 * (q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F03AtanP3 * (q11EdgeS004G039082F03AtanDown ^ 2)) = q11EdgeS004G039082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03AtanDown ^ 2) 3 q11EdgeS004G039082F03AtanP3 q11EdgeS004G039082F03AtanP4 q11EdgeS004G039082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4d3363ea0d4b123 : q11EdgeS004G039082F03AtanP5 = N3.frac (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanP5_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP5 = N3.frac (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4d3363ea0d4b123
  have hBridge2 : q11EdgeS004G039082F03AtanP4 = N3.frac (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f44a444e8c07ceb
  have hBridge3 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge10 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23762278475263052195178021048596235164754445935134122642436437948731924312109208652481 : Int) * (2207862485439211111729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03AtanP4 * (q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F03AtanP4 * (q11EdgeS004G039082F03AtanDown ^ 2)) = q11EdgeS004G039082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03AtanDown ^ 2) 4 q11EdgeS004G039082F03AtanP4 q11EdgeS004G039082F03AtanP5 q11EdgeS004G039082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01a89467505d3e39 : q11EdgeS004G039082F03AtanP6 = N3.frac (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanP6_exact : (q11EdgeS004G039082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G039082F03AtanP6 = N3.frac (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01a89467505d3e39
  have hBridge2 : q11EdgeS004G039082F03AtanP5 = N3.frac (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4d3363ea0d4b123
  have hBridge3 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46987897223 : Int) * (-46987897223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2207862485439211111729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F03AtanDown ^ 2) = (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanDown) := pow_two q11EdgeS004G039082F03AtanDown
  have hBridge10 : (q11EdgeS004G039082F03AtanDown ^ 2) = N3.frac (2207862485439211111729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52463843214092950194664822750097882050319250198699096502090163370543108075246625789765171184399606024049649 : Int) * (2207862485439211111729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F03AtanP5 * (q11EdgeS004G039082F03AtanDown ^ 2)) = N3.frac (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F03AtanP5 * (q11EdgeS004G039082F03AtanDown ^ 2)) = q11EdgeS004G039082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F03AtanDown ^ 2) 5 q11EdgeS004G039082F03AtanP5 q11EdgeS004G039082F03AtanP6 q11EdgeS004G039082F03AtanP5_exact hBridge19
def q11EdgeS004G039082F03AtanSeries : QI := ⟨((-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167 : Rat) / (45045 * 2 ^ 520)), ((-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G039082F03AtanShifted : QI := ⟨((2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G039082F03AtanPositive : QI := ⟨((20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G039082F03AtanValue : QI := ⟨((1504711261357 : Rat) / 1099511627776), ((1504711261359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a58cd530f4173b98 : q11EdgeS004G039082F03AtanSeries.lo = N3.frac (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84fae3fdd4690fa6 : q11EdgeS004G039082F03AtanSeries.hi = N3.frac (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanSeries_exact : atser q11EdgeS004G039082F03AtanRatio = q11EdgeS004G039082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082F03AtanRatio q11EdgeS004G039082F03AtanDown q11EdgeS004G039082F03AtanUp q11EdgeS004G039082F03AtanH0 q11EdgeS004G039082F03AtanP6 q11EdgeS004G039082F03AtanSeries
    q11EdgeS004G039082F03AtanDown_exact q11EdgeS004G039082F03AtanUp_exact q11EdgeS004G039082F03AtanH0_exact q11EdgeS004G039082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F03AtanDown = N3.frac (-46987897223) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082F03AtanUp = N3.frac (-23493948611) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G039082F03AtanH0 = N3.frac (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cdcab0e41ff73f2
  have hBridge7 : q11EdgeS004G039082F03AtanP6 = N3.frac (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01a89467505d3e39
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46987897223 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46987897222 rfl
  have hBridge11 : q11EdgeS004G039082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-46987897223 : Int) * (8942054848126621852915732089338936638710106148944822096212520738907658126063627138396102238637875986219785987830930266420853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-420168354166202581714990242293661008791819551018039630554853342045549057315098489537549649052916736355515068285255280059063048827991219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanH0) = N3.frac (-420168354166202581714990242293661008791819551018039630554853342045549057315098489537549649052916736355515068285255280059063048827991219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G039082F03AtanDown) = N3.frac (46987897223) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46987897223) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46987897223 : Int) * (115832951274360350941411626514455807621453976705925562769499930117574158220809054472304086316617710855023374427730216847982233121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) = N3.frac (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) / (13 : Rat)) = N3.frac (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-420168354166202581714990242293661008791819551018039630554853342045549057315098489537549649052916736355515068285255280059063048827991219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanH0) - (((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) / (13 : Rat))) = N3.frac (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-420168354166202581714990242293661008791819551018039630554853342045549057315098489537549649052916736355515068285255280059063048827991219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5442746809516411045101260801198511212292339547282666438501697955470256852560116391452432907848153634637369770872833870424492184819574522983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6603380835174581191861829016611694180024657637590189510135755747440321404013842772086945650298739979981181492568119639589776239029079540544882914171096507754977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanH0) + (((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) / (13 : Rat))) = N3.frac (-6603380835174581191861829016611694180024657637590189510135755747440321404013842772086945650298739979981181492568119639589776239029079540544882914171096507754977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23493948611 : Int) * 1099511627776 - (-46987897223 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G039082F03AtanUp - q11EdgeS004G039082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6603380835174581191861829016611694180024657637590189510135755747440321404013842772086945650298739979981181492568119639589776239029079540544882914171096507754977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanH0) + (((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F03AtanUp - q11EdgeS004G039082F03AtanDown)) = N3.frac (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G039082F03AtanSeries.lo = N3.frac (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a58cd530f4173b98
  have hBridge53 : q11EdgeS004G039082F03AtanSeries.hi = N3.frac (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84fae3fdd4690fa6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanH0) - (((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) / (13 : Rat))) = q11EdgeS004G039082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G039082F03AtanDown * q11EdgeS004G039082F03AtanH0) + (((-q11EdgeS004G039082F03AtanDown) * q11EdgeS004G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F03AtanUp - q11EdgeS004G039082F03AtanDown)) = q11EdgeS004G039082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_da9e0d15b857839f : q11EdgeS004G039082F03AtanShifted.lo = N3.frac (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7355cacacde036c8 : q11EdgeS004G039082F03AtanShifted.hi = N3.frac (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanShifted_exact : atanS q11EdgeS004G039082F03AtanReduced = q11EdgeS004G039082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082F03AtanReduced q11EdgeS004G039082F03AtanRatio q11EdgeS004G039082F03AtanIndex q11EdgeS004G039082F03AtanSeries q11EdgeS004G039082F03AtanShifted
    q11EdgeS004G039082F03AtanIndex_exact q11EdgeS004G039082F03AtanRatio_exact q11EdgeS004G039082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082F03AtanSeries.lo = N3.frac (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a58cd530f4173b98
  have hBridge9 : q11EdgeS004G039082F03AtanSeries.hi = N3.frac (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84fae3fdd4690fa6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6603380835174581229580064406560422722576394989895872211321668810109199822830609603495825638540346572746541543955824327626748751177818262586613754970747952027167 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G039082F03AtanSeries.lo) = N3.frac (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6603380835033962028412845146549110132808624461347743906799412121949870678767517902111809307940420791568686496727225235477412477700754086480409373359474666777057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G039082F03AtanSeries.hi) = N3.frac (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082F03AtanShifted.lo = N3.frac (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9e0d15b857839f
  have hBridge21 : q11EdgeS004G039082F03AtanShifted.hi = N3.frac (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7355cacacde036c8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G039082F03AtanSeries.lo) = q11EdgeS004G039082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G039082F03AtanSeries.hi) = q11EdgeS004G039082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_20c62d238c23ee27 : q11EdgeS004G039082F03AtanPositive.lo = N3.frac (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9ebe56b218248b8 : q11EdgeS004G039082F03AtanPositive.hi = N3.frac (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F03AtanPositive_exact : atanP q11EdgeS004G039082F03AtanMagnitude = q11EdgeS004G039082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082F03AtanMagnitude q11EdgeS004G039082F03AtanReduced q11EdgeS004G039082F03AtanShifted q11EdgeS004G039082F03AtanPositive
    q11EdgeS004G039082F03AtanReduced_exact q11EdgeS004G039082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F03AtanMagnitude = N3.frac (36813266339656271720061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (36813266339656271720061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29263830404306271720060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082F03AtanShifted.lo = N3.frac (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9e0d15b857839f
  have hBridge24 : q11EdgeS004G039082F03AtanShifted.hi = N3.frac (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7355cacacde036c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2982459976030385371362301352019022377899248048056828165589884276752822023493813229839844232944071876809778439641442184628563238575783645735741050690218978586498273735858316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F03AtanShifted.hi) = N3.frac (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2982459976016974879278137298043736284723442932352983173715746550803126022800562067510835260461765091412657415868039559298755138273688858962394479572749141257525705500043909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F03AtanShifted.lo) = N3.frac (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082F03AtanPositive.lo = N3.frac (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20c62d238c23ee27
  have hBridge46 : q11EdgeS004G039082F03AtanPositive.hi = N3.frac (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9ebe56b218248b8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F03AtanShifted.hi) = q11EdgeS004G039082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F03AtanShifted.lo) = q11EdgeS004G039082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082F03AtanValue_exact : atanI q11EdgeS004G039082F03AtanArgument = q11EdgeS004G039082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082F03AtanArgument q11EdgeS004G039082F03AtanMagnitude q11EdgeS004G039082F03AtanPositive q11EdgeS004G039082F03AtanValue
    q11EdgeS004G039082F03AtanMagnitude_exact q11EdgeS004G039082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F03AtanArgument = N3.frac (36813266339656271720061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (36813266339656271720061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36813266339656271720061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F03AtanPositive.lo = N3.frac (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20c62d238c23ee27
  have hBridge10 : q11EdgeS004G039082F03AtanPositive.hi = N3.frac (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9ebe56b218248b8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1504711261357 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7853512851367738958473753968995548207143189049411256930696047960456403342476368101879951974239707202881951544451796650624265624587652888058899313342629084872957197164899991552 rfl
  have hInt13 : (20178913002430111558610667275846376079030184765875098392297898049919795130690888422768761714755815474676898386356410909781665976883948449671362721288395965556986645996287695377 : Int) * 1099511627776 < ((1504711261357 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6891475141900432095000659020364372174016675046989728413531438007132631343428488430591738156642328073004217524200797689236753507523287864949819039183715107127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G039082F03AtanPositive.lo) = N3.frac (1504711261357) 1099511627776 := root129_rdn_cert (1504711261357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1504711261359 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7853516919897378433672589388140998764351973043643138239393741102670592513864267696877455262164590442381202290535630495424542328612601853195485404773396826013317128443444330495 rfl
  have hInt17 : (20178913002443522050768556269788003027473361946525742986077835096351496058105277014935715860667646542736377860784223711490904922529306208144014388066420506651002805994733823471 : Int) * 1099511627776 ≤ (1504711261359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6891471073370792619801823601218921616807891052757847104833744864918442172040588835594234868717444833504966778116963844436476803498338899813232947752947365986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G039082F03AtanPositive.hi) = N3.frac (1504711261359) 1099511627776 := root129_rup_cert (1504711261359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082F03AtanValue.lo = N3.frac (1504711261357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082F03AtanValue.hi = N3.frac (1504711261359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1504711261357 : Int) * 1099511627776 = (1504711261357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082F03AtanPositive.lo) = q11EdgeS004G039082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1504711261359 : Int) * 1099511627776 = (1504711261359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082F03AtanPositive.hi) = q11EdgeS004G039082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082F03 : EV := ⟨⟨((5285194166003 : Rat) / 1099511627776), ((5285194166011 : Rat) / 1099511627776)⟩, ⟨((3641675473059 : Rat) / 2199023255552), ((3641675473061 : Rat) / 2199023255552)⟩, ⟨((1504711261357 : Rat) / 1099511627776), ((1504711261359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082F03AtU_exact : edge q11EdgeS004G039082F03U q11EdgeS004G039082Y = q11EdgeS004G039082F03 := by
  refine q11Edge082_exact q11EdgeS004G039082F03U q11EdgeS004G039082Y q11EdgeS004G039082F03LogArgument q11EdgeS004G039082F03AtanArgument q11EdgeS004G039082F03LogValue q11EdgeS004G039082F03AtanValue q11EdgeS004G039082F03
    q11EdgeS004G039082F03LogArgument_exact q11EdgeS004G039082F03AtanArgument_exact q11EdgeS004G039082F03LogValue_exact q11EdgeS004G039082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F03U = N3.frac (36813266339656271720061) (7173642109874103445000) := rfl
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
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (36813266339656271720061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36813266339656271720061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082F03LogValue.lo = N3.frac (3641675473059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082F03LogValue.hi = N3.frac (3641675473061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3641675473059 : Int) * (2199023255552 : Int) = (3641675473059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) = N3.frac (3641675473059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3641675473061 : Int) * (2199023255552 : Int) = (3641675473061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) = N3.frac (3641675473061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082F03AtanValue.lo = N3.frac (1504711261357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082F03AtanValue.hi = N3.frac (1504711261359) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3641675473059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1442652217507 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) - (1 : Rat)) = N3.frac (1442652217507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36813266339656271720061 : Int) * (1442652217507 : Int) * (15775005826620269042481118576640000 : Int) = (53108740318580921449106134787307927 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) - (1 : Rat))) = N3.frac (53108740318580921449106134787307927) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (1504711261357 : Int) * (12324223302047085189438373888 : Int) = (17749564482522440008234296875 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.lo) = N3.frac (17749564482522440008234296875) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((53108740318580921449106134787307927 : Int) * 12324223302047085189438373888 + (17749564482522440008234296875 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (75828182856209644659646034787307927 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.lo)) = N3.frac (75828182856209644659646034787307927) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3641675473061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1442652217509 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) - (1 : Rat)) = N3.frac (1442652217509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36813266339656271720061 : Int) * (1442652217509 : Int) * (15775005826620269042481118576640000 : Int) = (53108740318654547981785447330748049 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) - (1 : Rat))) = N3.frac (53108740318654547981785447330748049) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (1504711261359 : Int) * (12324223302047085189438373888 : Int) = (17749564482546031995532265625 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.hi) = N3.frac (17749564482546031995532265625) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((53108740318654547981785447330748049 : Int) * 12324223302047085189438373888 + (17749564482546031995532265625 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (75828182856313468936066747330748049 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.hi)) = N3.frac (75828182856313468936066747330748049) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5285194166003 : Int) * 15775005826620269042481118576640000 ≤ (75828182856209644659646034787307927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10464891086482335437465522748260352 rfl
  have hInt80 : (75828182856209644659646034787307927 : Int) * 1099511627776 < ((5285194166003 : Int)+1) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5310114740137933605015595828379647 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.lo))) = N3.frac (5285194166003) 1099511627776 := root129_rdn_cert (5285194166003 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5285194166011 : Int)-1) * 15775005826620269042481118576640000 < (75828182856313468936066747330748049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14195849470143475779727343719809023 rfl
  have hInt84 : (75828182856313468936066747330748049 : Int) * 1099511627776 ≤ (5285194166011 : Int) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1579156356476793262753774856830976 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.hi))) = N3.frac (5285194166011) 1099511627776 := root129_rup_cert (5285194166011 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082F03.g.lo = N3.frac (5285194166003) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5285194166003 : Int) * 1099511627776 = (5285194166003 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.lo))) = q11EdgeS004G039082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082F03.g.hi = N3.frac (5285194166011) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5285194166011 : Int) * 1099511627776 = (5285194166011 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F03AtanValue.hi))) = q11EdgeS004G039082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082F03.l.lo = N3.frac (3641675473059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3641675473059 : Int) * 2199023255552 = (3641675473059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.lo) = q11EdgeS004G039082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082F03.l.hi = N3.frac (3641675473061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3641675473061 : Int) * 2199023255552 = (3641675473061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F03LogValue.hi) = q11EdgeS004G039082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082F03.a.lo = N3.frac (1504711261357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1504711261357 : Int) * 1099511627776 = (1504711261357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082F03AtanValue.lo = q11EdgeS004G039082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082F03.a.hi = N3.frac (1504711261359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1504711261359 : Int) * 1099511627776 = (1504711261359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082F03AtanValue.hi = q11EdgeS004G039082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082F03_exact : edge (q11EdgeS004G039082X + frequencyEdge 3) q11EdgeS004G039082Y = q11EdgeS004G039082F03 := by
  rw [q11EdgeS004G039082F03U_exact]
  exact q11EdgeS004G039082F03AtU_exact

end Li2Lean.P0.Q11Data
end
