/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P08U : Rat := ((57368315415249142951 : Rat) / 50322585762570245000)
def q11EdgeS002G024082P08LogArgument : Rat := ((3375707213458243535242845851540032988401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082P08AtanArgument : Rat := ((57368315415249142951 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082P08U_exact : q11EdgeS002G024082X - pinnedEdge 8 = q11EdgeS002G024082P08U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (40 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (57368315415249142951 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 8) = N3.frac (57368315415249142951) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P08U = N3.frac (57368315415249142951) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57368315415249142951 : Int) * 50322585762570245000 = (57368315415249142951 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 8) = q11EdgeS002G024082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P08LogArgument_exact : q11EdgeS002G024082P08U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P08LogArgument := by
  have hBridge1 : q11EdgeS002G024082P08U = N3.frac (57368315415249142951) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57368315415249142951 : Int) * (57368315415249142951 : Int) * (2532362637831237526480028559360025000000 : Int) = (3291123613583512445017845851540032988401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082P08U * q11EdgeS002G024082P08U) = N3.frac (3291123613583512445017845851540032988401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08U ^ 2) = (q11EdgeS002G024082P08U * q11EdgeS002G024082P08U) := pow_two q11EdgeS002G024082P08U
  have hBridge8 : (q11EdgeS002G024082P08U ^ 2) = N3.frac (3291123613583512445017845851540032988401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3291123613583512445017845851540032988401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (3375707213458243535242845851540032988401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P08U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P08LogArgument = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3375707213458243535242845851540032988401 : Int) * 2532362637831237526480028559360025000000 = (3375707213458243535242845851540032988401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P08U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P08AtanArgument_exact : q11EdgeS002G024082P08U / q11EdgeS002G024082Y = q11EdgeS002G024082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P08U = N3.frac (57368315415249142951) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57368315415249142951 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (57368315415249142951 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P08U / q11EdgeS002G024082Y) = N3.frac (57368315415249142951) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P08AtanArgument = N3.frac (57368315415249142951) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57368315415249142951 : Int) * 9196934265000000000 = (57368315415249142951 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P08U / q11EdgeS002G024082Y) = q11EdgeS002G024082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P08LogK : Int := 0
def q11EdgeS002G024082P08LogDown : Rat := ((366419611247 : Rat) / 274877906944)
def q11EdgeS002G024082P08LogUp : Rat := ((1465678444989 : Rat) / 1099511627776)
def q11EdgeS002G024082P08LogY : Rat := ((91541704303 : Rat) / 641297518191)
theorem q11EdgeS002G024082P08LogK_exact : logRed q11EdgeS002G024082P08LogArgument = q11EdgeS002G024082P08LogK := by
  have hBridge1 : q11EdgeS002G024082P08LogArgument = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (837513656193383731611573894926697571601 : Int) * 3375707213458243535242845851540032988401 + (-1116428132505959036920229476203439910308 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P08LogArgument.num = (3375707213458243535242845851540032988401 : Int) ∧ q11EdgeS002G024082P08LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (837513656193383731611573894926697571601) (-1116428132505959036920229476203439910308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3375707213458243535242845851540032988401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3375707213458243535242845851540032988401 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3375707213458243535242845851540032988401 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5064725275662475052960057118720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3375707213458243535242845851540032988401 : Int) * 1 * (5064725275662475052960057118720050000000 : Int) = (3375707213458243535242845851540032988401 : Int) * 2532362637831237526480028559360025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P08LogArgument / pow2z (1 : Int)) = N3.frac (3375707213458243535242845851540032988401) (5064725275662475052960057118720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5064725275662475052960057118720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5064725275662475052960057118720049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3375707213458243535242845851540032988401 : Int) * 3 ≤ (4 : Int) * 5064725275662475052960057118720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10131779462275169606111690920260101034797 rfl
  have hBridge42 : (q11EdgeS002G024082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5064725275662475052960057118720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5064725275662475052960057118720049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (3375707213458243535242845851540032988401 : Int) * 3 < (2 : Int) * 5064725275662475052960057118720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328910950219500191576682820001034796 rfl
  have hBridge46 : (q11EdgeS002G024082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3375707213458243535242845851540032988401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G024082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS002G024082P08LogDown_exact : rdn (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK) = q11EdgeS002G024082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogArgument = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3375707213458243535242845851540032988401 : Int) * 1 * (2532362637831237526480028559360025000000 : Int) = (3375707213458243535242845851540032988401 : Int) * 2532362637831237526480028559360025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK) = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2532362637831237526480028559360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465678444988 : Int) * 2532362637831237526480028559360025000000 ≤ (3375707213458243535242845851540032988401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2460405057770533564799213056716537426176 rfl
  have hInt18 : (3375707213458243535242845851540032988401 : Int) * 1099511627776 < ((1465678444988 : Int)+1) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71957580060703961680815502643487573823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK)) = N3.frac (1465678444988) 1099511627776 := root129_rdn_cert (1465678444988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P08LogDown = N3.frac (366419611247) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465678444988 : Int) * 274877906944 = (366419611247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK)) = q11EdgeS002G024082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P08LogUp_exact : rup (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK) = q11EdgeS002G024082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogArgument = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3375707213458243535242845851540032988401 : Int) * 1 * (2532362637831237526480028559360025000000 : Int) = (3375707213458243535242845851540032988401 : Int) * 2532362637831237526480028559360025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK) = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2532362637831237526480028559360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465678444989 : Int)-1) * 2532362637831237526480028559360025000000 < (3375707213458243535242845851540032988401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2460405057770533564799213056716537426175 rfl
  have hInt18 : (3375707213458243535242845851540032988401 : Int) * 1099511627776 ≤ (1465678444989 : Int) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71957580060703961680815502643487573824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK)) = N3.frac (1465678444989) 1099511627776 := root129_rup_cert (1465678444989 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P08LogUp = N3.frac (1465678444989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465678444989 : Int) * 1099511627776 = (1465678444989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P08LogArgument / pow2z q11EdgeS002G024082P08LogK)) = q11EdgeS002G024082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P08LogY_exact : logCoordinate q11EdgeS002G024082P08LogDown = q11EdgeS002G024082P08LogY := by
  have hBridge1 : q11EdgeS002G024082P08LogDown = N3.frac (366419611247) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366419611247 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (91541704303 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P08LogDown - (1 : Rat)) = N3.frac (91541704303) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366419611247 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (641297518191 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P08LogDown + (1 : Rat)) = N3.frac (641297518191) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91541704303 : Int) * 274877906944 * (641297518191 : Int) = (91541704303 : Int) * 274877906944 * (641297518191 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P08LogDown - (1 : Rat)) / (q11EdgeS002G024082P08LogDown + (1 : Rat))) = N3.frac (91541704303) (641297518191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P08LogDown = ((q11EdgeS002G024082P08LogDown - (1 : Rat)) / (q11EdgeS002G024082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P08LogDown = N3.frac (91541704303) (641297518191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt23 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91541704303 : Int) * 641297518191 = (91541704303 : Int) * 641297518191 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P08LogDown = q11EdgeS002G024082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P08LogH0 : Rat := ((651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676 : Rat) / 647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055)
def q11EdgeS002G024082P08LogH1 : Rat := ((530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269 : Rat) / 1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655)
def q11EdgeS002G024082P08LogH2 : Rat := ((776471821189101344808604264603167450861663232138342691162308199202774176 : Rat) / 3825780460514921024059827077589771279231581528965117501045109699758935255)
def q11EdgeS002G024082P08LogH3 : Rat := ((1890482186422268796546693357705143064259010070775 : Rat) / 13023537413857996821548202080644393275324011302797)
def q11EdgeS002G024082P08LogH4 : Rat := ((511034058650841859275508 : Rat) / 4523887575217295735037291)
def q11EdgeS002G024082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P08LogP1 : Rat := ((8379883626697888715809 : Rat) / 411262506837935975912481)
def q11EdgeS002G024082P08LogP2 : Rat := ((70222449596999360321243061546521535166524481 : Rat) / 169136849530623335344781845203173938640571575361)
def q11EdgeS002G024082P08LogP3 : Rat := ((588455955604512693458670944574192839723595145348377109010850220129 : Rat) / 69559644736634927710178674137995841440574209617547590928092903631980641)
def q11EdgeS002G024082P08LogP4 : Rat := ((4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361 : Rat) / 28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321)
def q11EdgeS002G024082P08LogP5 : Rat := ((41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049 : Rat) / 11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401)
def q11EdgeS002G024082P08LogP6 : Rat := ((346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641 : Rat) / 4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881)
theorem q11EdgeS002G024082P08LogH6_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 6 0 = q11EdgeS002G024082P08LogH6 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P08LogH5_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 5 1 = q11EdgeS002G024082P08LogH5 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8379883626697888715809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 411262506837935975912481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH6)) = q11EdgeS002G024082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 5 0 q11EdgeS002G024082P08LogH6 q11EdgeS002G024082P08LogH5 q11EdgeS002G024082P08LogH6_exact hBridge32
theorem q11EdgeS002G024082P08LogH4_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 4 2 = q11EdgeS002G024082P08LogH4 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH4 = N3.frac (511034058650841859275508) (4523887575217295735037291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4523887575217295735037291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8379883626697888715809 : Int) * (1 : Int) * (4523887575217295735037291 : Int) = (8379883626697888715809 : Int) * 411262506837935975912481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH5) = N3.frac (8379883626697888715809) (4523887575217295735037291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4523887575217295735037291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4523887575217295735037291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4523887575217295735037291 + (8379883626697888715809 : Int) * 9) * (4523887575217295735037291 : Int) = (511034058650841859275508 : Int) * 9 * 4523887575217295735037291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH5)) = N3.frac (511034058650841859275508) (4523887575217295735037291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4523887575217295735037291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4523887575217295735037291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (511034058650841859275508 : Int) * 4523887575217295735037291 = (511034058650841859275508 : Int) * 4523887575217295735037291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH5)) = q11EdgeS002G024082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 4 1 q11EdgeS002G024082P08LogH5 q11EdgeS002G024082P08LogH4 q11EdgeS002G024082P08LogH5_exact hBridge32
theorem q11EdgeS002G024082P08LogH3_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 3 3 = q11EdgeS002G024082P08LogH3 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH3 = N3.frac (1890482186422268796546693357705143064259010070775) (13023537413857996821548202080644393275324011302797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P08LogH4 = N3.frac (511034058650841859275508) (4523887575217295735037291) := rfl
  have hInt19 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4523887575217295735037291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1860505344836856688792600297234913325046287328971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8379883626697888715809 : Int) * (511034058650841859275508 : Int) * (1860505344836856688792600297234913325046287328971 : Int) = (4282405940773158250584722924318534173246105972 : Int) * 411262506837935975912481 * 4523887575217295735037291 := rfl
  have hBridge23 : ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH4) = N3.frac (4282405940773158250584722924318534173246105972) (1860505344836856688792600297234913325046287328971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1860505344836856688792600297234913325046287328971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13023537413857996821548202080644393275324011302797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1860505344836856688792600297234913325046287328971 + (4282405940773158250584722924318534173246105972 : Int) * 7) * (13023537413857996821548202080644393275324011302797 : Int) = (1890482186422268796546693357705143064259010070775 : Int) * 7 * 1860505344836856688792600297234913325046287328971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH4)) = N3.frac (1890482186422268796546693357705143064259010070775) (13023537413857996821548202080644393275324011302797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13023537413857996821548202080644393275324011302797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13023537413857996821548202080644393275324011302797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1890482186422268796546693357705143064259010070775 : Int) * 13023537413857996821548202080644393275324011302797 = (1890482186422268796546693357705143064259010070775 : Int) * 13023537413857996821548202080644393275324011302797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH4)) = q11EdgeS002G024082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 3 2 q11EdgeS002G024082P08LogH4 q11EdgeS002G024082P08LogH3 q11EdgeS002G024082P08LogH4_exact hBridge32
theorem q11EdgeS002G024082P08LogH2_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 2 4 = q11EdgeS002G024082P08LogH2 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH2 = N3.frac (776471821189101344808604264603167450861663232138342691162308199202774176) (3825780460514921024059827077589771279231581528965117501045109699758935255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P08LogH3 = N3.frac (1890482186422268796546693357705143064259010070775) (13023537413857996821548202080644393275324011302797) := rfl
  have hInt19 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13023537413857996821548202080644393275324011302797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (765156092102984204811965415517954255846316305793023500209021939951787051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8379883626697888715809 : Int) * (1890482186422268796546693357705143064259010070775 : Int) * (765156092102984204811965415517954255846316305793023500209021939951787051 : Int) = (2263145817223427999327769817042639003069385269063838190657251850197425 : Int) * 411262506837935975912481 * 13023537413857996821548202080644393275324011302797 := rfl
  have hBridge23 : ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH3) = N3.frac (2263145817223427999327769817042639003069385269063838190657251850197425) (765156092102984204811965415517954255846316305793023500209021939951787051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (765156092102984204811965415517954255846316305793023500209021939951787051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3825780460514921024059827077589771279231581528965117501045109699758935255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 765156092102984204811965415517954255846316305793023500209021939951787051 + (2263145817223427999327769817042639003069385269063838190657251850197425 : Int) * 5) * (3825780460514921024059827077589771279231581528965117501045109699758935255 : Int) = (776471821189101344808604264603167450861663232138342691162308199202774176 : Int) * 5 * 765156092102984204811965415517954255846316305793023500209021939951787051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH3)) = N3.frac (776471821189101344808604264603167450861663232138342691162308199202774176) (3825780460514921024059827077589771279231581528965117501045109699758935255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3825780460514921024059827077589771279231581528965117501045109699758935255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3825780460514921024059827077589771279231581528965117501045109699758935255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (776471821189101344808604264603167450861663232138342691162308199202774176 : Int) * 3825780460514921024059827077589771279231581528965117501045109699758935255 = (776471821189101344808604264603167450861663232138342691162308199202774176 : Int) * 3825780460514921024059827077589771279231581528965117501045109699758935255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH3)) = q11EdgeS002G024082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 2 3 q11EdgeS002G024082P08LogH3 q11EdgeS002G024082P08LogH2 q11EdgeS002G024082P08LogH3_exact hBridge32
theorem q11EdgeS002G024082P08LogH1_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 1 5 = q11EdgeS002G024082P08LogH1 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH1 = N3.frac (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269) (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P08LogH2 = N3.frac (776471821189101344808604264603167450861663232138342691162308199202774176) (3825780460514921024059827077589771279231581528965117501045109699758935255) := rfl
  have hInt19 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3825780460514921024059827077589771279231581528965117501045109699758935255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8379883626697888715809 : Int) * (776471821189101344808604264603167450861663232138342691162308199202774176 : Int) * (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) = (6506743500974841131167740393737086048329396677397969148034661624629697933963937603278868148384 : Int) * 411262506837935975912481 * 3825780460514921024059827077589771279231581528965117501045109699758935255 := rfl
  have hBridge23 : ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH2) = N3.frac (6506743500974841131167740393737086048329396677397969148034661624629697933963937603278868148384) (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 + (6506743500974841131167740393737086048329396677397969148034661624629697933963937603278868148384 : Int) * 3) * (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) = (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269 : Int) * 3 * 1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH2)) = N3.frac (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269) (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269 : Int) * 1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 = (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269 : Int) * 1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH2)) = q11EdgeS002G024082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 1 4 q11EdgeS002G024082P08LogH2 q11EdgeS002G024082P08LogH1 q11EdgeS002G024082P08LogH2_exact hBridge32
theorem q11EdgeS002G024082P08LogH0_exact : hsum (q11EdgeS002G024082P08LogY ^ 2) 0 6 = q11EdgeS002G024082P08LogH0 := by
  have hBridge1 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt2 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge6 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge8 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P08LogH0 = N3.frac (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676) (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P08LogH1 = N3.frac (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269) (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655) := rfl
  have hInt19 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8379883626697888715809 : Int) * (530973431101961359316301776590707448651771627484601441139420879467024433461848088205289409954269 : Int) * (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) = (4449495561502925497379826165321573317817210876591978893278206239647218796206070348282023383540411387773566133827338621 : Int) * 411262506837935975912481 * 1573400062802959554555402108590911087810326692421610415974158653527184206583652451806031625417655 := rfl
  have hBridge23 : ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH1) = N3.frac (4449495561502925497379826165321573317817210876591978893278206239647218796206070348282023383540411387773566133827338621) (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 + (4449495561502925497379826165321573317817210876591978893278206239647218796206070348282023383540411387773566133827338621 : Int) * 1) * (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) = (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676 : Int) * 1 * 647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH1)) = N3.frac (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676) (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676 : Int) * 647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 = (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676 : Int) * 647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P08LogY ^ 2) * q11EdgeS002G024082P08LogH1)) = q11EdgeS002G024082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 0 5 q11EdgeS002G024082P08LogH1 q11EdgeS002G024082P08LogH0 q11EdgeS002G024082P08LogH1_exact hBridge32
theorem q11EdgeS002G024082P08LogP0_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P08LogP0 := by
  have hBridge1 : q11EdgeS002G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P08LogP1_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P08LogP1 := by
  have hBridge1 : q11EdgeS002G024082P08LogP1 = N3.frac (8379883626697888715809) (411262506837935975912481) := rfl
  have hBridge2 : q11EdgeS002G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt4 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge8 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge10 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8379883626697888715809 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 1 * 411262506837935975912481 := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogP0 * (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8379883626697888715809 : Int) * 411262506837935975912481 = (8379883626697888715809 : Int) * 411262506837935975912481 := rfl
  have hBridge19 : (q11EdgeS002G024082P08LogP0 * (q11EdgeS002G024082P08LogY ^ 2)) = q11EdgeS002G024082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 0 q11EdgeS002G024082P08LogP0 q11EdgeS002G024082P08LogP1 q11EdgeS002G024082P08LogP0_exact hBridge19
theorem q11EdgeS002G024082P08LogP2_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P08LogP2 := by
  have hBridge1 : q11EdgeS002G024082P08LogP2 = N3.frac (70222449596999360321243061546521535166524481) (169136849530623335344781845203173938640571575361) := rfl
  have hBridge2 : q11EdgeS002G024082P08LogP1 = N3.frac (8379883626697888715809) (411262506837935975912481) := rfl
  have hBridge3 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt4 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge8 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge10 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge9.trans hBridge8
  have hInt11 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169136849530623335344781845203173938640571575361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8379883626697888715809 : Int) * (8379883626697888715809 : Int) * (169136849530623335344781845203173938640571575361 : Int) = (70222449596999360321243061546521535166524481 : Int) * 411262506837935975912481 * 411262506837935975912481 := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogP1 * (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (70222449596999360321243061546521535166524481) (169136849530623335344781845203173938640571575361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169136849530623335344781845203173938640571575361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169136849530623335344781845203173938640571575361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70222449596999360321243061546521535166524481 : Int) * 169136849530623335344781845203173938640571575361 = (70222449596999360321243061546521535166524481 : Int) * 169136849530623335344781845203173938640571575361 := rfl
  have hBridge19 : (q11EdgeS002G024082P08LogP1 * (q11EdgeS002G024082P08LogY ^ 2)) = q11EdgeS002G024082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 1 q11EdgeS002G024082P08LogP1 q11EdgeS002G024082P08LogP2 q11EdgeS002G024082P08LogP1_exact hBridge19
theorem q11EdgeS002G024082P08LogP3_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P08LogP3 := by
  have hBridge1 : q11EdgeS002G024082P08LogP3 = N3.frac (588455955604512693458670944574192839723595145348377109010850220129) (69559644736634927710178674137995841440574209617547590928092903631980641) := rfl
  have hBridge2 : q11EdgeS002G024082P08LogP2 = N3.frac (70222449596999360321243061546521535166524481) (169136849530623335344781845203173938640571575361) := rfl
  have hBridge3 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt4 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge8 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge10 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge9.trans hBridge8
  have hInt11 : (169136849530623335344781845203173938640571575361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69559644736634927710178674137995841440574209617547590928092903631980641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70222449596999360321243061546521535166524481 : Int) * (8379883626697888715809 : Int) * (69559644736634927710178674137995841440574209617547590928092903631980641 : Int) = (588455955604512693458670944574192839723595145348377109010850220129 : Int) * 169136849530623335344781845203173938640571575361 * 411262506837935975912481 := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogP2 * (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (588455955604512693458670944574192839723595145348377109010850220129) (69559644736634927710178674137995841440574209617547590928092903631980641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69559644736634927710178674137995841440574209617547590928092903631980641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69559644736634927710178674137995841440574209617547590928092903631980641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588455955604512693458670944574192839723595145348377109010850220129 : Int) * 69559644736634927710178674137995841440574209617547590928092903631980641 = (588455955604512693458670944574192839723595145348377109010850220129 : Int) * 69559644736634927710178674137995841440574209617547590928092903631980641 := rfl
  have hBridge19 : (q11EdgeS002G024082P08LogP2 * (q11EdgeS002G024082P08LogY ^ 2)) = q11EdgeS002G024082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 2 q11EdgeS002G024082P08LogP2 q11EdgeS002G024082P08LogP3 q11EdgeS002G024082P08LogP2_exact hBridge19
theorem q11EdgeS002G024082P08LogP4_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P08LogP4 := by
  have hBridge1 : q11EdgeS002G024082P08LogP4 = N3.frac (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361) (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321) := rfl
  have hBridge2 : q11EdgeS002G024082P08LogP3 = N3.frac (588455955604512693458670944574192839723595145348377109010850220129) (69559644736634927710178674137995841440574209617547590928092903631980641) := rfl
  have hBridge3 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt4 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge8 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge10 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge9.trans hBridge8
  have hInt11 : (69559644736634927710178674137995841440574209617547590928092903631980641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588455955604512693458670944574192839723595145348377109010850220129 : Int) * (8379883626697888715809 : Int) * (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 : Int) = (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361 : Int) * 69559644736634927710178674137995841440574209617547590928092903631980641 * 411262506837935975912481 := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogP3 * (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361) (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361 : Int) * 28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 = (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361 : Int) * 28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 := rfl
  have hBridge19 : (q11EdgeS002G024082P08LogP3 * (q11EdgeS002G024082P08LogY ^ 2)) = q11EdgeS002G024082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 3 q11EdgeS002G024082P08LogP3 q11EdgeS002G024082P08LogP4 q11EdgeS002G024082P08LogP3_exact hBridge19
theorem q11EdgeS002G024082P08LogP5_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P08LogP5 := by
  have hBridge1 : q11EdgeS002G024082P08LogP5 = N3.frac (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049) (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401) := rfl
  have hBridge2 : q11EdgeS002G024082P08LogP4 = N3.frac (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361) (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321) := rfl
  have hBridge3 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt4 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge8 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge10 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge9.trans hBridge8
  have hInt11 : (28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4931192427403115622790465236082343659890981781595378179977046416527336970127072772319361 : Int) * (8379883626697888715809 : Int) * (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 : Int) = (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049 : Int) * 28607273869144719173734583792562019778369576225847462108621066427766985574248226396473302280321 * 411262506837935975912481 := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogP4 * (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049) (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049 : Int) * 11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 = (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049 : Int) * 11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 := rfl
  have hBridge19 : (q11EdgeS002G024082P08LogP4 * (q11EdgeS002G024082P08LogY ^ 2)) = q11EdgeS002G024082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 4 q11EdgeS002G024082P08LogP4 q11EdgeS002G024082P08LogP5 q11EdgeS002G024082P08LogP4_exact hBridge19
theorem q11EdgeS002G024082P08LogP6_exact : (q11EdgeS002G024082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P08LogP6 := by
  have hBridge1 : q11EdgeS002G024082P08LogP6 = N3.frac (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641) (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881) := rfl
  have hBridge2 : q11EdgeS002G024082P08LogP5 = N3.frac (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049) (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401) := rfl
  have hBridge3 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hInt4 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge8 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge10 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge9.trans hBridge8
  have hInt11 : (11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41322818682491985859374037883523439059924516003635748104165145710973287458079356775494031099301234290717478049 : Int) * (8379883626697888715809 : Int) * (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 : Int) = (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641 : Int) * 11765099165223837231793730853731565772281997057378228375060306630876385746358530098912829099225517922636855786024586401 * 411262506837935975912481 := rfl
  have hBridge15 : (q11EdgeS002G024082P08LogP5 * (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641) (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641 : Int) * 4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 = (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641 : Int) * 4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 := rfl
  have hBridge19 : (q11EdgeS002G024082P08LogP5 * (q11EdgeS002G024082P08LogY ^ 2)) = q11EdgeS002G024082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08LogY ^ 2) 5 q11EdgeS002G024082P08LogP5 q11EdgeS002G024082P08LogP6 q11EdgeS002G024082P08LogP5_exact hBridge19
def q11EdgeS002G024082P08LogPositive : QI := ⟨((158028480319 : Rat) / 549755813888), ((158028480343 : Rat) / 549755813888)⟩
theorem q11EdgeS002G024082P08LogPositive_exact : logPos q11EdgeS002G024082P08LogArgument q11EdgeS002G024082P08LogK = q11EdgeS002G024082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P08LogArgument q11EdgeS002G024082P08LogK q11EdgeS002G024082P08LogDown q11EdgeS002G024082P08LogUp q11EdgeS002G024082P08LogY q11EdgeS002G024082P08LogH0 q11EdgeS002G024082P08LogP6 q11EdgeS002G024082P08LogPositive
    q11EdgeS002G024082P08LogDown_exact q11EdgeS002G024082P08LogUp_exact q11EdgeS002G024082P08LogY_exact q11EdgeS002G024082P08LogH0_exact q11EdgeS002G024082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P08LogDown = N3.frac (366419611247) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G024082P08LogUp = N3.frac (1465678444989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P08LogY = N3.frac (91541704303) (641297518191) := rfl
  have hBridge7 : q11EdgeS002G024082P08LogH0 = N3.frac (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676) (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055) := rfl
  have hBridge8 : q11EdgeS002G024082P08LogP6 = N3.frac (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641) (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (366419611247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366419611246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (641297518191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641297518190 rfl
  have hInt15 : (0 : Int) * 641297518191 ≤ (91541704303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91541704303 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G024082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91541704303 : Int) * (651529949648813973246035023120557690793327049032394539521595070937848434845925225788487623840943897132800634365179590676 : Int) * (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) = (59642161995300207433543091153683860451055250208095043204917703066694830313697048383578244083222779335743285193308090209152967878828 : Int) * 641297518191 * 647080454087311047748655196955236117475509838155802560628316864698201216049719155440205600457403485745027068231352252055 := rfl
  have hBridge21 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0) = N3.frac (59642161995300207433543091153683860451055250208095043204917703066694830313697048383578244083222779335743285193308090209152967878828) (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (59642161995300207433543091153683860451055250208095043204917703066694830313697048383578244083222779335743285193308090209152967878828 : Int) * (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) = (119284323990600414867086182307367720902110500416190086409835406133389660627394096767156488166445558671486570386616180418305935757656 : Int) * 1 * 414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) = N3.frac (119284323990600414867086182307367720902110500416190086409835406133389660627394096767156488166445558671486570386616180418305935757656) (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3102946371653762757587636103202183145204087812205962319357534219640502758183070528795670318158038101407182884880283915763632143082546040774252566338596271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91541704303 : Int) * (346280411686420214043124523992974496728597373660524152676607267962709999997638875115196597491431465759809165051226981398847756776641 : Int) * (3102946371653762757587636103202183145204087812205962319357534219640502758183070528795670318158038101407182884880283915763632143082546040774252566338596271 : Int) = (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * 641297518191 * 4838544175886863201602544221442156273726036725319572038046615300285006304715862512655070931119554954465530753196159324451284890381176598770881 := rfl
  have hBridge31 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) = N3.frac (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223) (3102946371653762757587636103202183145204087812205962319357534219640502758183070528795670318158038101407182884880283915763632143082546040774252566338596271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (641297518191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91541704303 : Int) * (91541704303 : Int) * (411262506837935975912481 : Int) = (8379883626697888715809 : Int) * 641297518191 * 641297518191 := rfl
  have hBridge36 : (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) = N3.frac (8379883626697888715809) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G024082P08LogY ^ 2) = (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogY) := pow_two q11EdgeS002G024082P08LogY
  have hBridge38 : (q11EdgeS002G024082P08LogY ^ 2) = N3.frac (8379883626697888715809) (411262506837935975912481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 411262506837935975912481 - (8379883626697888715809 : Int) * 1) * (411262506837935975912481 : Int) = (402882623211238087196672 : Int) * 1 * 411262506837935975912481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2)) = N3.frac (402882623211238087196672) (411262506837935975912481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3102946371653762757587636103202183145204087812205962319357534219640502758183070528795670318158038101407182884880283915763632143082546040774252566338596271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (411262506837935975912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3039720745534167110307954712272139727112734624600489255661645452426483289345655726472959876500741231098883942402476918539140980509699652784693963393073152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (402882623211238087196672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * 411262506837935975912481 * (3039720745534167110307954712272139727112734624600489255661645452426483289345655726472959876500741231098883942402476918539140980509699652784693963393073152 : Int) = (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * 3102946371653762757587636103202183145204087812205962319357534219640502758183070528795670318158038101407182884880283915763632143082546040774252566338596271 * (402882623211238087196672 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))) = N3.frac (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223) (3039720745534167110307954712272139727112734624600489255661645452426483289345655726472959876500741231098883942402476918539140980509699652784693963393073152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3039720745534167110307954712272139727112734624600489255661645452426483289345655726472959876500741231098883942402476918539140980509699652784693963393073152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * (1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 : Int) = (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * 1 * 3039720745534167110307954712272139727112734624600489255661645452426483289345655726472959876500741231098883942402476918539140980509699652784693963393073152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2)))) = N3.frac (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223) (1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G024082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G024082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G024082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465678444989 : Int) * 274877906944 - (366419611247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G024082P08LogUp - q11EdgeS002G024082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465678444988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (366419611247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1465678444988 : Int) = (1 : Int) * 1099511627776 * (366419611247 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G024082P08LogUp - q11EdgeS002G024082P08LogDown) / q11EdgeS002G024082P08LogDown) = N3.frac (1) (1465678444988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((119284323990600414867086182307367720902110500416190086409835406133389660627394096767156488166445558671486570386616180418305935757656 : Int) * 1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 - (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * 414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505) * (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 : Int) = (8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717 : Int) * 414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 * 1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) = N3.frac (8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717) (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G024082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717 : Int) * 1 + (0 : Int) * 27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560) * (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 : Int) = (8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717 : Int) * 27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogK : Rat) * L2.lo)) = N3.frac (8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717) (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((119284323990600414867086182307367720902110500416190086409835406133389660627394096767156488166445558671486570386616180418305935757656 : Int) * 1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 + (31699099052519384794537673265572500228949501623574102688311608509103084050324988603972871989272330814774319808828742178548602655762134839586223 : Int) * 414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505) * (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) = (24028790680399607907319767004128326444634178342184029816886433368217928570763073168689767540750467986198579710170745764918876690020335494621524436878102681 : Int) * 414971089276097896945868475765187221859450983431720258516742414928506780074623091246356407672111789820198305476883019058770179632505 * 1519860372767083555153977356136069863556367312300244627830822726213241644672827863236479938250370615549441971201238459269570490254849826392346981696536576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) = N3.frac (24028790680399607907319767004128326444634178342184029816886433368217928570763073168689767540750467986198579710170745764918876690020335494621524436878102681) (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465678444988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24028790680399607907319767004128326444634178342184029816886433368217928570763073168689767540750467986198579710170745764918876690020335494621524436878102681 : Int) * 1465678444988 + (1 : Int) * 83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680) * (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) = (24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041 : Int) * 83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 * 1465678444988 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogUp - q11EdgeS002G024082P08LogDown) / q11EdgeS002G024082P08LogDown)) = N3.frac (24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041) (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G024082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041 : Int) * 1 + (0 : Int) * 83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680) * (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Int) = (24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041 : Int) * 83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogUp - q11EdgeS002G024082P08LogDown) / q11EdgeS002G024082P08LogDown)) + ((q11EdgeS002G024082P08LogK : Rat) * L2.hi)) = N3.frac (24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041) (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (316056960638 : Int) * 27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 ≤ (8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20482000061711964658314712341049694323903003760126460139206256660029627337925136127202507486007635188064035980095306613575632028916923684558965948769370112 rfl
  have hInt114 : (8009596892304235670514211558909727461807067772333194879431094024167883878253911307718006264771150689126207773515190195315905016793329734162563201507872717 : Int) * 1099511627776 < ((316056960638 : Int)+1) * 27864106834063198511156251529161280831866734058837818176898416647242763485668510826002132201256794618406436138689371753275458988005580150526361331103170560 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7382106772351233852841539188111586507963730298711358037692159987213136147743374698799624715249159430342400158594065139699826959088656465967395382333800447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogK : Rat) * L2.lo))) = N3.frac (316056960638) 1099511627776 := root129_rdn_cert (316056960638 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((316056960686 : Int)-1) * 83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 < (24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29203674419167456882665992677577358368760064422679552987463953567867174220188112883788185713939054200123478668339099201746081797883323543767214153600598015 rfl
  have hInt118 : (24028790680456641099551009781148386712977501468366539841921770211717130943261441130242880200476212775002156146283826643071127258048340698573577373631910041 : Int) * 1099511627776 ≤ (316056960686 : Int) * 83592320502189595533468754587483842495600202176513454530695249941728290457005532478006396603770383855219308416068115259826376964016740451579083993309511680 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54388646083022138650802761909906484126840137753833901543231296373861116236817419594218210889831329655095829747729016058080295166133416907811869839708913664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogUp - q11EdgeS002G024082P08LogDown) / q11EdgeS002G024082P08LogDown)) + ((q11EdgeS002G024082P08LogK : Rat) * L2.hi))) = N3.frac (316056960686) 1099511627776 := root129_rup_cert (316056960686 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G024082P08LogPositive.lo = N3.frac (158028480319) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G024082P08LogPositive.hi = N3.frac (158028480343) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (316056960638 : Int) * 549755813888 = (158028480319 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogK : Rat) * L2.lo))) = q11EdgeS002G024082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (316056960686 : Int) * 549755813888 = (158028480343 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P08LogY * q11EdgeS002G024082P08LogP6) / ((1 : Rat) - (q11EdgeS002G024082P08LogY ^ 2))))) + ((q11EdgeS002G024082P08LogUp - q11EdgeS002G024082P08LogDown) / q11EdgeS002G024082P08LogDown)) + ((q11EdgeS002G024082P08LogK : Rat) * L2.hi))) = q11EdgeS002G024082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G024082P08LogValue : QI := ⟨((158028480319 : Rat) / 549755813888), ((158028480343 : Rat) / 549755813888)⟩
theorem q11EdgeS002G024082P08LogValue_exact : logI q11EdgeS002G024082P08LogArgument = q11EdgeS002G024082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P08LogArgument q11EdgeS002G024082P08LogK q11EdgeS002G024082P08LogPositive q11EdgeS002G024082P08LogValue q11EdgeS002G024082P08LogK_exact q11EdgeS002G024082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P08LogArgument = N3.frac (3375707213458243535242845851540032988401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (3375707213458243535242845851540032988401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3375707213458243535242845851540032988400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P08LogPositive.lo = N3.frac (158028480319) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G024082P08LogPositive.hi = N3.frac (158028480343) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G024082P08LogValue.lo = N3.frac (158028480319) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G024082P08LogValue.hi = N3.frac (158028480343) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158028480319 : Int) * 549755813888 = (158028480319 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G024082P08LogPositive.lo = q11EdgeS002G024082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158028480343 : Int) * 549755813888 = (158028480343 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G024082P08LogPositive.hi = q11EdgeS002G024082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P08AtanMagnitude : Rat := ((57368315415249142951 : Rat) / 9196934265000000000)
def q11EdgeS002G024082P08AtanReduced : Rat := ((9196934265000000000 : Rat) / 57368315415249142951)
def q11EdgeS002G024082P08AtanRatio : Rat := ((-20580578355249142951 : Rat) / 238670195925996571804)
def q11EdgeS002G024082P08AtanDown : Rat := ((-94811105845 : Rat) / 1099511627776)
def q11EdgeS002G024082P08AtanUp : Rat := ((-23702776461 : Rat) / 274877906944)
def q11EdgeS002G024082P08AtanIndex : Nat := 1
theorem q11EdgeS002G024082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P08AtanArgument = q11EdgeS002G024082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P08AtanArgument = N3.frac (57368315415249142951) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (57368315415249142951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57368315415249142951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P08AtanMagnitude = N3.frac (57368315415249142951) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57368315415249142951 : Int) * 9196934265000000000 = (57368315415249142951 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082P08AtanArgument = q11EdgeS002G024082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P08AtanMagnitude = q11EdgeS002G024082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P08AtanMagnitude = N3.frac (57368315415249142951) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (57368315415249142951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48171381150249142950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (57368315415249142951 : Int) = (9196934265000000000 : Int) * 1 * (57368315415249142951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P08AtanMagnitude) = N3.frac (9196934265000000000) (57368315415249142951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P08AtanReduced = N3.frac (9196934265000000000) (57368315415249142951) := rfl
  have hInt14 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 57368315415249142951 = (9196934265000000000 : Int) * 57368315415249142951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P08AtanMagnitude) = q11EdgeS002G024082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P08AtanIndex_exact : atIdx q11EdgeS002G024082P08AtanReduced = q11EdgeS002G024082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P08AtanReduced = N3.frac (9196934265000000000) (57368315415249142951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (57368315415249142951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57368315415249142950 rfl
  have hInt12 : (1 : Int) * 57368315415249142951 ≤ (9196934265000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16207158704750857049 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G024082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (57368315415249142951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57368315415249142950 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (9196934265000000000 : Int) * 8 < (3 : Int) * 57368315415249142951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98529472125747428852 rfl
  have hBridge25 : q11EdgeS002G024082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G024082P08AtanIndex]
theorem q11EdgeS002G024082P08AtanRatio_exact : (q11EdgeS002G024082P08AtanReduced - (q11EdgeS002G024082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P08AtanReduced * ((q11EdgeS002G024082P08AtanIndex : Rat) / 4)) = q11EdgeS002G024082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P08AtanReduced = N3.frac (9196934265000000000) (57368315415249142951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G024082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G024082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G024082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229473261660996571804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 4 - (1 : Int) * 57368315415249142951) * (229473261660996571804 : Int) = (-20580578355249142951 : Int) * 57368315415249142951 * 4 := rfl
  have hBridge16 : (q11EdgeS002G024082P08AtanReduced - ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20580578355249142951) (229473261660996571804) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (1 : Int) * (57368315415249142951 : Int) = (2299233566250000000 : Int) * 57368315415249142951 * 4 := rfl
  have hBridge22 : (q11EdgeS002G024082P08AtanReduced * ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2299233566250000000) (57368315415249142951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 57368315415249142951 + (2299233566250000000 : Int) * 1) * (57368315415249142951 : Int) = (59667548981499142951 : Int) * 1 * 57368315415249142951 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P08AtanReduced * ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59667548981499142951) (57368315415249142951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229473261660996571804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57368315415249142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238670195925996571804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59667548981499142951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20580578355249142951 : Int) * 57368315415249142951 * (238670195925996571804 : Int) = (-20580578355249142951 : Int) * 229473261660996571804 * (59667548981499142951 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P08AtanReduced - ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P08AtanReduced * ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20580578355249142951) (238670195925996571804) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P08AtanRatio = N3.frac (-20580578355249142951) (238670195925996571804) := rfl
  have hInt35 : (238670195925996571804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (238670195925996571804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20580578355249142951 : Int) * 238670195925996571804 = (-20580578355249142951 : Int) * 238670195925996571804 := rfl
  have hBridge38 : ((q11EdgeS002G024082P08AtanReduced - ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P08AtanReduced * ((q11EdgeS002G024082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P08AtanDown_exact : rdn q11EdgeS002G024082P08AtanRatio = q11EdgeS002G024082P08AtanDown := by
  have hBridge1 : q11EdgeS002G024082P08AtanRatio = N3.frac (-20580578355249142951) (238670195925996571804) := rfl
  have hInt2 : 0 < (238670195925996571804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94811105845 : Int) * 238670195925996571804 ≤ (-20580578355249142951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35050796333260387404 rfl
  have hInt4 : (-20580578355249142951 : Int) * 1099511627776 < ((-94811105845 : Int)+1) * 238670195925996571804 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203619399592736184399 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P08AtanRatio) = N3.frac (-94811105845) 1099511627776 := root129_rdn_cert (-94811105845 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94811105845 : Int) * 1099511627776 = (-94811105845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P08AtanRatio) = q11EdgeS002G024082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P08AtanUp_exact : rup q11EdgeS002G024082P08AtanRatio = q11EdgeS002G024082P08AtanUp := by
  have hBridge1 : q11EdgeS002G024082P08AtanRatio = N3.frac (-20580578355249142951) (238670195925996571804) := rfl
  have hInt2 : 0 < (238670195925996571804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94811105844 : Int)-1) * 238670195925996571804 < (-20580578355249142951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35050796333260387403 rfl
  have hInt4 : (-20580578355249142951 : Int) * 1099511627776 ≤ (-94811105844 : Int) * 238670195925996571804 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203619399592736184400 rfl
  have hBridge5 : (rup q11EdgeS002G024082P08AtanRatio) = N3.frac (-94811105844) 1099511627776 := root129_rup_cert (-94811105844 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P08AtanUp = N3.frac (-23702776461) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94811105844 : Int) * 274877906944 = (-23702776461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P08AtanRatio) = q11EdgeS002G024082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P08AtanH0 : Rat := ((1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G024082P08AtanH1 : Rat := ((491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G024082P08AtanH2 : Rat := ((1217959259167962271875490102192137167366732168851500272780421987690387674893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G024082P08AtanH3 : Rat := ((143856977590345370371951393388077631399016600477199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G024082P08AtanH4 : Rat := ((13217281703636954783291711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P08AtanP1 : Rat := ((8989145791551793164025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082P08AtanP2 : Rat := ((80804742061773314077100278433414720554200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082P08AtanP3 : Rat := ((726365607042017752522776916341571244461216114527932939373382515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082P08AtanP4 : Rat := ((6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082P08AtanP5 : Rat := ((58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082P08AtanP6 : Rat := ((527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082P08AtanH6_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 6 0 = q11EdgeS002G024082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P08AtanH5_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 5 1 = q11EdgeS002G024082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8989145791551793164025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH6)) = q11EdgeS002G024082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P08AtanDown ^ 2) 5 0 q11EdgeS002G024082P08AtanH6 q11EdgeS002G024082P08AtanH5 q11EdgeS002G024082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_09fe1232f588607c : q11EdgeS002G024082P08AtanH4 = N3.frac (13217281703636954783291711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanH4_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 4 2 = q11EdgeS002G024082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH4 = N3.frac (13217281703636954783291711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09fe1232f588607c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8989145791551793164025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8989145791551793164025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH5) = N3.frac (-8989145791551793164025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8989145791551793164025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217281703636954783291711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH5)) = N3.frac (13217281703636954783291711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217281703636954783291711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217281703636954783291711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH5)) = q11EdgeS002G024082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P08AtanDown ^ 2) 4 1 q11EdgeS002G024082P08AtanH5 q11EdgeS002G024082P08AtanH4 q11EdgeS002G024082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bed0ad8e1add1844 : q11EdgeS002G024082P08AtanH3 = N3.frac (143856977590345370371951393388077631399016600477199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanH3_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 3 3 = q11EdgeS002G024082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH3 = N3.frac (143856977590345370371951393388077631399016600477199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bed0ad8e1add1844
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P08AtanH4 = N3.frac (13217281703636954783291711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09fe1232f588607c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8989145791551793164025 : Int) * (13217281703636954783291711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-118812072202002647173343578690626792417245896775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH4) = N3.frac (-118812072202002647173343578690626792417245896775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-118812072202002647173343578690626792417245896775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143856977590345370371951393388077631399016600477199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH4)) = N3.frac (143856977590345370371951393388077631399016600477199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143856977590345370371951393388077631399016600477199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143856977590345370371951393388077631399016600477199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH4)) = q11EdgeS002G024082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P08AtanDown ^ 2) 3 2 q11EdgeS002G024082P08AtanH4 q11EdgeS002G024082P08AtanH3 q11EdgeS002G024082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41e5599d39bd8e51 : q11EdgeS002G024082P08AtanH2 = N3.frac (1217959259167962271875490102192137167366732168851500272780421987690387674893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanH2_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 2 4 = q11EdgeS002G024082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH2 = N3.frac (1217959259167962271875490102192137167366732168851500272780421987690387674893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41e5599d39bd8e51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P08AtanH3 = N3.frac (143856977590345370371951393388077631399016600477199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bed0ad8e1add1844
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8989145791551793164025 : Int) * (143856977590345370371951393388077631399016600477199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1293151344691613705147013164541072820342834336660733039570221961079565975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH3) = N3.frac (-1293151344691613705147013164541072820342834336660733039570221961079565975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1293151344691613705147013164541072820342834336660733039570221961079565975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217959259167962271875490102192137167366732168851500272780421987690387674893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH3)) = N3.frac (1217959259167962271875490102192137167366732168851500272780421987690387674893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217959259167962271875490102192137167366732168851500272780421987690387674893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217959259167962271875490102192137167366732168851500272780421987690387674893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH3)) = q11EdgeS002G024082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P08AtanDown ^ 2) 2 3 q11EdgeS002G024082P08AtanH3 q11EdgeS002G024082P08AtanH2 q11EdgeS002G024082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_febc3fbac23d49a3 : q11EdgeS002G024082P08AtanH1 = N3.frac (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanH1_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 1 5 = q11EdgeS002G024082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH1 = N3.frac (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_febc3fbac23d49a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P08AtanH2 = N3.frac (1217959259167962271875490102192137167366732168851500272780421987690387674893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41e5599d39bd8e51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8989145791551793164025 : Int) * (1217959259167962271875490102192137167366732168851500272780421987690387674893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2189682669766245562309238883818522729133098597022771020414960412747312362317009188514214304664865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH2) = N3.frac (-2189682669766245562309238883818522729133098597022771020414960412747312362317009188514214304664865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2189682669766245562309238883818522729133098597022771020414960412747312362317009188514214304664865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH2)) = N3.frac (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH2)) = q11EdgeS002G024082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P08AtanDown ^ 2) 1 4 q11EdgeS002G024082P08AtanH2 q11EdgeS002G024082P08AtanH1 q11EdgeS002G024082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aabf6a90859e66a0 : q11EdgeS002G024082P08AtanH0 = N3.frac (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanH0_exact : hsum (-q11EdgeS002G024082P08AtanDown ^ 2) 0 6 = q11EdgeS002G024082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge8 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (-8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P08AtanH0 = N3.frac (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aabf6a90859e66a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P08AtanH1 = N3.frac (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_febc3fbac23d49a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8989145791551793164025 : Int) * (491223322627963983470940775241348015744091646067364018837351650994185444293010957866790027777684191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4415678063313251172353158464954213736906012957978294816479705547366985021393623545809174812513854963152656080039112428775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH1) = N3.frac (-4415678063313251172353158464954213736906012957978294816479705547366985021393623545809174812513854963152656080039112428775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4415678063313251172353158464954213736906012957978294816479705547366985021393623545809174812513854963152656080039112428775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH1)) = N3.frac (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P08AtanDown ^ 2)) * q11EdgeS002G024082P08AtanH1)) = q11EdgeS002G024082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P08AtanDown ^ 2) 0 5 q11EdgeS002G024082P08AtanH1 q11EdgeS002G024082P08AtanH0 q11EdgeS002G024082P08AtanH1_exact hBridge33
theorem q11EdgeS002G024082P08AtanP0_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_166511c592d8787f : q11EdgeS002G024082P08AtanP1 = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanP1_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP1 = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_166511c592d8787f
  have hBridge2 : q11EdgeS002G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge10 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8989145791551793164025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08AtanP0 * (q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8989145791551793164025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8989145791551793164025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P08AtanP0 * (q11EdgeS002G024082P08AtanDown ^ 2)) = q11EdgeS002G024082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08AtanDown ^ 2) 0 q11EdgeS002G024082P08AtanP0 q11EdgeS002G024082P08AtanP1 q11EdgeS002G024082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb4c27569572e2a4 : q11EdgeS002G024082P08AtanP2 = N3.frac (80804742061773314077100278433414720554200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanP2_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP2 = N3.frac (80804742061773314077100278433414720554200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb4c27569572e2a4
  have hBridge2 : q11EdgeS002G024082P08AtanP1 = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_166511c592d8787f
  have hBridge3 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge10 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8989145791551793164025 : Int) * (8989145791551793164025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80804742061773314077100278433414720554200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08AtanP1 * (q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (80804742061773314077100278433414720554200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80804742061773314077100278433414720554200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80804742061773314077100278433414720554200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P08AtanP1 * (q11EdgeS002G024082P08AtanDown ^ 2)) = q11EdgeS002G024082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08AtanDown ^ 2) 1 q11EdgeS002G024082P08AtanP1 q11EdgeS002G024082P08AtanP2 q11EdgeS002G024082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d065a2874a03c7cc : q11EdgeS002G024082P08AtanP3 = N3.frac (726365607042017752522776916341571244461216114527932939373382515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanP3_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP3 = N3.frac (726365607042017752522776916341571244461216114527932939373382515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d065a2874a03c7cc
  have hBridge2 : q11EdgeS002G024082P08AtanP2 = N3.frac (80804742061773314077100278433414720554200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb4c27569572e2a4
  have hBridge3 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge10 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80804742061773314077100278433414720554200625 : Int) * (8989145791551793164025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (726365607042017752522776916341571244461216114527932939373382515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08AtanP2 * (q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (726365607042017752522776916341571244461216114527932939373382515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726365607042017752522776916341571244461216114527932939373382515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (726365607042017752522776916341571244461216114527932939373382515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P08AtanP2 * (q11EdgeS002G024082P08AtanDown ^ 2)) = q11EdgeS002G024082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08AtanDown ^ 2) 2 q11EdgeS002G024082P08AtanP2 q11EdgeS002G024082P08AtanP3 q11EdgeS002G024082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b096b5b97eb4959 : q11EdgeS002G024082P08AtanP4 = N3.frac (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanP4_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP4 = N3.frac (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b096b5b97eb4959
  have hBridge2 : q11EdgeS002G024082P08AtanP3 = N3.frac (726365607042017752522776916341571244461216114527932939373382515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d065a2874a03c7cc
  have hBridge3 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge10 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726365607042017752522776916341571244461216114527932939373382515625 : Int) * (8989145791551793164025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08AtanP3 * (q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P08AtanP3 * (q11EdgeS002G024082P08AtanDown ^ 2)) = q11EdgeS002G024082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08AtanDown ^ 2) 3 q11EdgeS002G024082P08AtanP3 q11EdgeS002G024082P08AtanP4 q11EdgeS002G024082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d226952c235de994 : q11EdgeS002G024082P08AtanP5 = N3.frac (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanP5_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP5 = N3.frac (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d226952c235de994
  have hBridge2 : q11EdgeS002G024082P08AtanP4 = N3.frac (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b096b5b97eb4959
  have hBridge3 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge10 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6529406339669717416786054545948556771022521223271353530133184503623317723538332750390625 : Int) * (8989145791551793164025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08AtanP4 * (q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P08AtanP4 * (q11EdgeS002G024082P08AtanDown ^ 2)) = q11EdgeS002G024082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08AtanDown ^ 2) 4 q11EdgeS002G024082P08AtanP4 q11EdgeS002G024082P08AtanP5 q11EdgeS002G024082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6ad86a196774de9 : q11EdgeS002G024082P08AtanP6 = N3.frac (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanP6_exact : (q11EdgeS002G024082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P08AtanP6 = N3.frac (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6ad86a196774de9
  have hBridge2 : q11EdgeS002G024082P08AtanP5 = N3.frac (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d226952c235de994
  have hBridge3 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94811105845 : Int) * (-94811105845 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8989145791551793164025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P08AtanDown ^ 2) = (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanDown) := pow_two q11EdgeS002G024082P08AtanDown
  have hBridge10 : (q11EdgeS002G024082P08AtanDown ^ 2) = N3.frac (8989145791551793164025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58693785519573638430633002216095911885166836305942713256591320775708513820903715033770417171320698523447265625 : Int) * (8989145791551793164025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P08AtanP5 * (q11EdgeS002G024082P08AtanDown ^ 2)) = N3.frac (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P08AtanP5 * (q11EdgeS002G024082P08AtanDown ^ 2)) = q11EdgeS002G024082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P08AtanDown ^ 2) 5 q11EdgeS002G024082P08AtanP5 q11EdgeS002G024082P08AtanP6 q11EdgeS002G024082P08AtanP5_exact hBridge19
def q11EdgeS002G024082P08AtanSeries : QI := ⟨((-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105 : Rat) / (9009 * 2 ^ 520)), ((-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G024082P08AtanShifted : QI := ⟨((2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G024082P08AtanPositive : QI := ⟨((20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G024082P08AtanValue : QI := ⟨((1552329092245 : Rat) / 1099511627776), ((1552329092247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7d6dd8915e97da15 : q11EdgeS002G024082P08AtanSeries.lo = N3.frac (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e94a357cce8960e : q11EdgeS002G024082P08AtanSeries.hi = N3.frac (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanSeries_exact : atser q11EdgeS002G024082P08AtanRatio = q11EdgeS002G024082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P08AtanRatio q11EdgeS002G024082P08AtanDown q11EdgeS002G024082P08AtanUp q11EdgeS002G024082P08AtanH0 q11EdgeS002G024082P08AtanP6 q11EdgeS002G024082P08AtanSeries
    q11EdgeS002G024082P08AtanDown_exact q11EdgeS002G024082P08AtanUp_exact q11EdgeS002G024082P08AtanH0_exact q11EdgeS002G024082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P08AtanDown = N3.frac (-94811105845) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P08AtanUp = N3.frac (-23702776461) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G024082P08AtanH0 = N3.frac (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aabf6a90859e66a0
  have hBridge7 : q11EdgeS002G024082P08AtanP6 = N3.frac (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6ad86a196774de9
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-94811105845 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94811105844 rfl
  have hBridge11 : q11EdgeS002G024082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-94811105845 : Int) * (1785083487450914401459198827733133015173580101472673599575167228535301817036277324332535055010621662221928242097074900480793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-169245739470870374558782922505105995715086294048311497024458327138235804894047313602065375077784948016173076441460553154377306512535085 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanH0) = N3.frac (-169245739470870374558782922505105995715086294048311497024458327138235804894047313602065375077784948016173076441460553154377306512535085) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G024082P08AtanDown) = N3.frac (94811105845) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94811105845) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94811105845 : Int) * (527606995093518949633730763855132558551258741914334740227863146816338878633223876014447671479252721259633141329653846724453369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) = N3.frac (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) / (13 : Rat)) = N3.frac (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-169245739470870374558782922505105995715086294048311497024458327138235804894047313602065375077784948016173076441460553154377306512535085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanH0) - (((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) / (13 : Rat))) = N3.frac (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-169245739470870374558782922505105995715086294048311497024458327138235804894047313602065375077784948016173076441460553154377306512535085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (50023002656374020807236871434101673255309052437621528978504512230978680197483197842386954929833217476851359488475654899003554931358653564453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2659872075979342857996961390833982309497372794637919376659492902308106391458422593106786004919985971470498094032600884965202897993778896350975077116834794388855 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanH0) + (((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) / (13 : Rat))) = N3.frac (-2659872075979342857996961390833982309497372794637919376659492902308106391458422593106786004919985971470498094032600884965202897993778896350975077116834794388855) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23702776461 : Int) * 1099511627776 - (-94811105845 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G024082P08AtanUp - q11EdgeS002G024082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2659872075979342857996961390833982309497372794637919376659492902308106391458422593106786004919985971470498094032600884965202897993778896350975077116834794388855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanH0) + (((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P08AtanUp - q11EdgeS002G024082P08AtanDown)) = N3.frac (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G024082P08AtanSeries.lo = N3.frac (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d6dd8915e97da15
  have hBridge53 : q11EdgeS002G024082P08AtanSeries.hi = N3.frac (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e94a357cce8960e
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanH0) - (((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) / (13 : Rat))) = q11EdgeS002G024082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G024082P08AtanDown * q11EdgeS002G024082P08AtanH0) + (((-q11EdgeS002G024082P08AtanDown) * q11EdgeS002G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P08AtanUp - q11EdgeS002G024082P08AtanDown)) = q11EdgeS002G024082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ee0f3cffa9a1dc08 : q11EdgeS002G024082P08AtanShifted.lo = N3.frac (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4aa627e6d4ec253 : q11EdgeS002G024082P08AtanShifted.hi = N3.frac (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanShifted_exact : atanS q11EdgeS002G024082P08AtanReduced = q11EdgeS002G024082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P08AtanReduced q11EdgeS002G024082P08AtanRatio q11EdgeS002G024082P08AtanIndex q11EdgeS002G024082P08AtanSeries q11EdgeS002G024082P08AtanShifted
    q11EdgeS002G024082P08AtanIndex_exact q11EdgeS002G024082P08AtanRatio_exact q11EdgeS002G024082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G024082P08AtanSeries.lo = N3.frac (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d6dd8915e97da15
  have hBridge9 : q11EdgeS002G024082P08AtanSeries.hi = N3.frac (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e94a357cce8960e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2659872075979412189878643125226821139801180459557051235006171445747270598712374729557539716632195519790030842872023800949453925251468915278109940210675126420105 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G024082P08AtanSeries.lo) = N3.frac (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2659872075951219025307164616821465500054166159389430255992224177210016246409157619111758736448322133787999094864422004142730145728113805538080368954510426193271 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G024082P08AtanSeries.hi) = N3.frac (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G024082P08AtanShifted.lo = N3.frac (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee0f3cffa9a1dc08
  have hBridge21 : q11EdgeS002G024082P08AtanShifted.hi = N3.frac (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4aa627e6d4ec253
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G024082P08AtanSeries.lo) = q11EdgeS002G024082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G024082P08AtanSeries.hi) = q11EdgeS002G024082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G024082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_afa69a493593780d : q11EdgeS002G024082P08AtanPositive.lo = N3.frac (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf8927153917bdc1 : q11EdgeS002G024082P08AtanPositive.hi = N3.frac (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P08AtanPositive_exact : atanP q11EdgeS002G024082P08AtanMagnitude = q11EdgeS002G024082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P08AtanMagnitude q11EdgeS002G024082P08AtanReduced q11EdgeS002G024082P08AtanShifted q11EdgeS002G024082P08AtanPositive
    q11EdgeS002G024082P08AtanReduced_exact q11EdgeS002G024082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P08AtanMagnitude = N3.frac (57368315415249142951) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (57368315415249142951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48171381150249142950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P08AtanShifted.lo = N3.frac (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee0f3cffa9a1dc08
  have hBridge24 : q11EdgeS002G024082P08AtanShifted.hi = N3.frac (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4aa627e6d4ec253
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2343881604532074033116625508059384033376561439208312905545623415918680239466878587673040455792850613174971904149986650147873402937755029668809090449561414023767675286151285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P08AtanShifted.hi) = N3.frac (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2343881604518630484612118695713177224013536611028693473807567418472503047381397024224333095180409135697133441410842877597045307505148828120191725925647960220256303949750940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P08AtanShifted.lo) = N3.frac (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P08AtanPositive.lo = N3.frac (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afa69a493593780d
  have hBridge46 : q11EdgeS002G024082P08AtanPositive.hi = N3.frac (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8927153917bdc1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P08AtanShifted.hi) = q11EdgeS002G024082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P08AtanShifted.lo) = q11EdgeS002G024082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P08AtanValue_exact : atanI q11EdgeS002G024082P08AtanArgument = q11EdgeS002G024082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P08AtanArgument q11EdgeS002G024082P08AtanMagnitude q11EdgeS002G024082P08AtanPositive q11EdgeS002G024082P08AtanValue
    q11EdgeS002G024082P08AtanMagnitude_exact q11EdgeS002G024082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P08AtanArgument = N3.frac (57368315415249142951) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (57368315415249142951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57368315415249142951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P08AtanPositive.lo = N3.frac (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afa69a493593780d
  have hBridge10 : q11EdgeS002G024082P08AtanPositive.hi = N3.frac (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8927153917bdc1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1552329092245 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7474804743706307781367055324185685427406558063461556027162583315304292357723855528725057615291452402659643102871166216179697572652031758281385522781360553672957197164899991552 rfl
  have hInt13 : (20817491373928422896856343119806014423552871374723613652342158910753936914717823064935565491907036738311704921847866444262355812521977065738294681529053530119717244445994726627 : Int) * 1099511627776 < ((1552329092245 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7270183249561863272107357665174234953753306032939429317064902652284742328181001003746632515590582873226525965781428123681321559458908994727332829744983638327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P08AtanPositive.lo) = N3.frac (1552329092245) 1099511627776 := root129_rdn_cert (1552329092245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1552329092247 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7511154730775461192830777382180794416608791398684839958384614661357529543464742874850393111014503341290872528200353749972173499583668012927800331296538150813317128443444330495 rfl
  have hInt17 : (20817491373941866445434574872118562088183268267850032685986014228682119033524442058222218025949002498451901835241420393192614753297846238986217141713521687688272207545026792221 : Int) * 1099511627776 ≤ (1552329092247 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7233833262492709860643635607179125964551072697716145385842871306231505142440113657621297019867531934595296540452240589888845632527272740080918021229806041186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G024082P08AtanPositive.hi) = N3.frac (1552329092247) 1099511627776 := root129_rup_cert (1552329092247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P08AtanValue.lo = N3.frac (1552329092245) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082P08AtanValue.hi = N3.frac (1552329092247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1552329092245 : Int) * 1099511627776 = (1552329092245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P08AtanPositive.lo) = q11EdgeS002G024082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1552329092247 : Int) * 1099511627776 = (1552329092247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P08AtanPositive.hi) = q11EdgeS002G024082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P08 : EV := ⟨⟨((-394799203383 : Rat) / 549755813888), ((-789598406737 : Rat) / 1099511627776)⟩, ⟨((158028480319 : Rat) / 1099511627776), ((158028480343 : Rat) / 1099511627776)⟩, ⟨((1552329092245 : Rat) / 1099511627776), ((1552329092247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082P08AtU_exact : edge q11EdgeS002G024082P08U q11EdgeS002G024082Y = q11EdgeS002G024082P08 := by
  refine q11Edge082_exact q11EdgeS002G024082P08U q11EdgeS002G024082Y q11EdgeS002G024082P08LogArgument q11EdgeS002G024082P08AtanArgument q11EdgeS002G024082P08LogValue q11EdgeS002G024082P08AtanValue q11EdgeS002G024082P08
    q11EdgeS002G024082P08LogArgument_exact q11EdgeS002G024082P08AtanArgument_exact q11EdgeS002G024082P08LogValue_exact q11EdgeS002G024082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P08U = N3.frac (57368315415249142951) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (57368315415249142951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57368315415249142951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P08LogValue.lo = N3.frac (158028480319) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G024082P08LogValue.hi = N3.frac (158028480343) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158028480319 : Int) * (1099511627776 : Int) = (158028480319 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) = N3.frac (158028480319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158028480343 : Int) * (1099511627776 : Int) = (158028480343 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) = N3.frac (158028480343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P08AtanValue.lo = N3.frac (1552329092245) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082P08AtanValue.hi = N3.frac (1552329092247) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158028480319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941483147457 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941483147457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57368315415249142951 : Int) * (-941483147457 : Int) * (55330268185700972333493125120000 : Int) = (-54011302161454695039329205125607 : Int) * 50322585762570245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) - (1 : Rat))) = N3.frac (-54011302161454695039329205125607) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1552329092245 : Int) * (172907088080315538542166016 : Int) = (44614589434451207109140625 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.lo) = N3.frac (44614589434451207109140625) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-54011302161454695039329205125607 : Int) * 172907088080315538542166016 + (44614589434451207109140625 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (-39734633542430308764404205125607 : Int) * 55330268185700972333493125120000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.lo)) = N3.frac (-39734633542430308764404205125607) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158028480343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941483147433 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941483147433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (57368315415249142951 : Int) * (-941483147433 : Int) * (55330268185700972333493125120000 : Int) = (-54011302160077855469363225694783 : Int) * 50322585762570245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) - (1 : Rat))) = N3.frac (-54011302160077855469363225694783) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1552329092247 : Int) * (172907088080315538542166016 : Int) = (44614589434508687948296875 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.hi) = N3.frac (44614589434508687948296875) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-54011302160077855469363225694783 : Int) * 172907088080315538542166016 + (44614589434508687948296875 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (-39734633541035075325908225694783 : Int) * 55330268185700972333493125120000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.hi)) = N3.frac (-39734633541035075325908225694783) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-789598406766 : Int) * 55330268185700972333493125120000 ≤ (-39734633542430308764404205125607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44587224834869949690737451859968 rfl
  have hInt80 : (-39734633542430308764404205125607 : Int) * 1099511627776 < ((-789598406766 : Int)+1) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10743043350831022642755673260031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.lo))) = N3.frac (-789598406766) 1099511627776 := root129_rdn_cert (-789598406766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-789598406737 : Int)-1) * 55330268185700972333493125120000 < (-39734633541035075325908225694783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29415104723462649569640177467391 rfl
  have hInt84 : (-39734633541035075325908225694783 : Int) * 1099511627776 ≤ (-789598406737 : Int) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25915163462238322763852947652608 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.hi))) = N3.frac (-789598406737) 1099511627776 := root129_rup_cert (-789598406737 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P08.g.lo = N3.frac (-394799203383) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-789598406766 : Int) * 549755813888 = (-394799203383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.lo))) = q11EdgeS002G024082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P08.g.hi = N3.frac (-789598406737) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-789598406737 : Int) * 1099511627776 = (-789598406737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P08AtanValue.hi))) = q11EdgeS002G024082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P08.l.lo = N3.frac (158028480319) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158028480319 : Int) * 1099511627776 = (158028480319 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.lo) = q11EdgeS002G024082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P08.l.hi = N3.frac (158028480343) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158028480343 : Int) * 1099511627776 = (158028480343 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P08LogValue.hi) = q11EdgeS002G024082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P08.a.lo = N3.frac (1552329092245) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1552329092245 : Int) * 1099511627776 = (1552329092245 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082P08AtanValue.lo = q11EdgeS002G024082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P08.a.hi = N3.frac (1552329092247) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1552329092247 : Int) * 1099511627776 = (1552329092247 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082P08AtanValue.hi = q11EdgeS002G024082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P08_exact : edge (q11EdgeS002G024082X - pinnedEdge 8) q11EdgeS002G024082Y = q11EdgeS002G024082P08 := by
  rw [q11EdgeS002G024082P08U_exact]
  exact q11EdgeS002G024082P08AtU_exact

end Li2Lean.P0.Q11Data
end
