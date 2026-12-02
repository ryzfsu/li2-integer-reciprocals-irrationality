/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G032.Coordinates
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
def q11EdgeS000G032082E0U : Rat := ((5737082081673448 : Rat) / 2385667853775625)
def q11EdgeS000G032082E0LogArgument : Rat := ((32932640907244371486212584771204 : Rat) / 5691411108538396866567844140625)
def q11EdgeS000G032082E0AtanArgument : Rat := ((2868541040836724 : Rat) / 68062646484375)
theorem q11EdgeS000G032082E0U_exact : q11EdgeS000G032082X = q11EdgeS000G032082E0U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : q11EdgeS000G032082E0U = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5737082081673448 : Int) * 2385667853775625 = (5737082081673448 : Int) * 2385667853775625 := rfl
  have hBridge6 : q11EdgeS000G032082X = q11EdgeS000G032082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G032082E0LogArgument_exact : q11EdgeS000G032082E0U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082E0LogArgument := by
  have hBridge1 : q11EdgeS000G032082E0U = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hInt2 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5737082081673448 : Int) * (5737082081673448 : Int) * (5691411108538396866567844140625 : Int) = (32914110811858543468024108208704 : Int) * 2385667853775625 * 2385667853775625 := rfl
  have hBridge6 : (q11EdgeS000G032082E0U * q11EdgeS000G032082E0U) = N3.frac (32914110811858543468024108208704) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0U ^ 2) = (q11EdgeS000G032082E0U * q11EdgeS000G032082E0U) := pow_two q11EdgeS000G032082E0U
  have hBridge8 : (q11EdgeS000G032082E0U ^ 2) = N3.frac (32914110811858543468024108208704) (5691411108538396866567844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32914110811858543468024108208704 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 5691411108538396866567844140625) * (5691411108538396866567844140625 : Int) = (32932640907244371486212584771204 : Int) * 5691411108538396866567844140625 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082E0U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (32932640907244371486212584771204) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082E0LogArgument = N3.frac (32932640907244371486212584771204) (5691411108538396866567844140625) := rfl
  have hInt23 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32932640907244371486212584771204 : Int) * 5691411108538396866567844140625 = (32932640907244371486212584771204 : Int) * 5691411108538396866567844140625 := rfl
  have hBridge26 : ((q11EdgeS000G032082E0U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082E0AtanArgument_exact : q11EdgeS000G032082E0U / q11EdgeS000G032082Y = q11EdgeS000G032082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G032082E0U = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5737082081673448 : Int) * 3817068566041 * (68062646484375 : Int) = (2868541040836724 : Int) * 2385667853775625 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082E0U / q11EdgeS000G032082Y) = N3.frac (2868541040836724) (68062646484375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082E0AtanArgument = N3.frac (2868541040836724) (68062646484375) := rfl
  have hInt10 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2868541040836724 : Int) * 68062646484375 = (2868541040836724 : Int) * 68062646484375 := rfl
  have hBridge13 : (q11EdgeS000G032082E0U / q11EdgeS000G032082Y) = q11EdgeS000G032082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082E0LogK : Int := 3
def q11EdgeS000G032082E0LogDown : Rat := ((12426146431 : Rat) / 17179869184)
def q11EdgeS000G032082E0LogUp : Rat := ((795273371585 : Rat) / 1099511627776)
def q11EdgeS000G032082E0LogY : Rat := ((-4753722753 : Rat) / 29606015615)
theorem q11EdgeS000G032082E0LogK_exact : logRed q11EdgeS000G032082E0LogArgument = q11EdgeS000G032082E0LogK := by
  have hBridge1 : q11EdgeS000G032082E0LogArgument = N3.frac (32932640907244371486212584771204) (5691411108538396866567844140625) := rfl
  have hInt2 : (5691411108538396866567844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2661563049032904645364148392269 : Int) * 32932640907244371486212584771204 + (-15400802801662478053385771582147 : Int) * 5691411108538396866567844140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082E0LogArgument.num = (32932640907244371486212584771204 : Int) ∧ q11EdgeS000G032082E0LogArgument.den = (5691411108538396866567844140625 : Nat) := N3.canonical hInt2 (2661563049032904645364148392269) (-15400802801662478053385771582147) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 104 ≤ 32932640907244371486212584771204 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (32932640907244371486212584771204 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 32932640907244371486212584771204 = 104 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 102 ≤ 5691411108538396866567844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (5691411108538396866567844140625 : Nat) < 2 ^ (102 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 5691411108538396866567844140625 = 102 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32932640907244371486212584771204 : Int) * 1 * (5691411108538396866567844140625 : Int) = (8233160226811092871553146192801 : Int) * 5691411108538396866567844140625 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082E0LogArgument / pow2z (2 : Int)) = N3.frac (8233160226811092871553146192801) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (5691411108538396866567844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5691411108538396866567844140624 rfl
  have hInt41 : (4 : Int) * 5691411108538396866567844140625 < (8233160226811092871553146192801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1933836246279691148388062015902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (104 : Int) - 102 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G032082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 32932640907244371486212584771204 : Int) - (Nat.log2 5691411108538396866567844140625 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G032082E0LogDown_exact : rdn (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK) = q11EdgeS000G032082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogArgument = N3.frac (32932640907244371486212584771204) (5691411108538396866567844140625) := rfl
  have hInt10 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11382822217076793733135688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32932640907244371486212584771204 : Int) * 1 * (11382822217076793733135688281250 : Int) = (8233160226811092871553146192801 : Int) * 5691411108538396866567844140625 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK) = N3.frac (8233160226811092871553146192801) (11382822217076793733135688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11382822217076793733135688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795273371584 : Int) * 11382822217076793733135688281250 ≤ (8233160226811092871553146192801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5762388059569095754599092840576 rfl
  have hInt18 : (8233160226811092871553146192801 : Int) * 1099511627776 < ((795273371584 : Int)+1) * 11382822217076793733135688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5620434157507697978536595440673 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK)) = N3.frac (795273371584) 1099511627776 := root129_rdn_cert (795273371584 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082E0LogDown = N3.frac (12426146431) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795273371584 : Int) * 17179869184 = (12426146431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK)) = q11EdgeS000G032082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082E0LogUp_exact : rup (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK) = q11EdgeS000G032082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogArgument = N3.frac (32932640907244371486212584771204) (5691411108538396866567844140625) := rfl
  have hInt10 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11382822217076793733135688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32932640907244371486212584771204 : Int) * 1 * (11382822217076793733135688281250 : Int) = (8233160226811092871553146192801 : Int) * 5691411108538396866567844140625 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK) = N3.frac (8233160226811092871553146192801) (11382822217076793733135688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11382822217076793733135688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795273371585 : Int)-1) * 11382822217076793733135688281250 < (8233160226811092871553146192801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5762388059569095754599092840575 rfl
  have hInt18 : (8233160226811092871553146192801 : Int) * 1099511627776 ≤ (795273371585 : Int) * 11382822217076793733135688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5620434157507697978536595440674 rfl
  have hBridge19 : (rup (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK)) = N3.frac (795273371585) 1099511627776 := root129_rup_cert (795273371585 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082E0LogUp = N3.frac (795273371585) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795273371585 : Int) * 1099511627776 = (795273371585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082E0LogArgument / pow2z q11EdgeS000G032082E0LogK)) = q11EdgeS000G032082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082E0LogY_exact : logCoordinate q11EdgeS000G032082E0LogDown = q11EdgeS000G032082E0LogY := by
  have hBridge1 : q11EdgeS000G032082E0LogDown = N3.frac (12426146431) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12426146431 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4753722753 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082E0LogDown - (1 : Rat)) = N3.frac (-4753722753) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12426146431 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (29606015615 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082E0LogDown + (1 : Rat)) = N3.frac (29606015615) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4753722753 : Int) * 17179869184 * (29606015615 : Int) = (-4753722753 : Int) * 17179869184 * (29606015615 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082E0LogDown - (1 : Rat)) / (q11EdgeS000G032082E0LogDown + (1 : Rat))) = N3.frac (-4753722753) (29606015615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082E0LogDown = ((q11EdgeS000G032082E0LogDown - (1 : Rat)) / (q11EdgeS000G032082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082E0LogDown = N3.frac (-4753722753) (29606015615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt23 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4753722753 : Int) * 29606015615 = (-4753722753 : Int) * 29606015615 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082E0LogDown = q11EdgeS000G032082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082E0LogH0 : Rat := ((40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268 : Rat) / 39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125)
def q11EdgeS000G032082E0LogH1 : Rat := ((46165906140777653590240432437212135586187152190634840279416123642737635610830389190381 : Rat) / 136348916382577347182646203983405481487491135097190662237142929321542421598942777734375)
def q11EdgeS000G032082E0LogH2 : Rat := ((10565406226786046315576916201025024635295766668261674439866466528 : Rat) / 51852596492126063066350923001340642584208591608597125936844578125)
def q11EdgeS000G032082E0LogH3 : Rat := ((8624124398128570997494707357524259013779767 : Rat) / 59157604643467593478239715209704131612098125)
def q11EdgeS000G032082E0LogH4 : Rat := ((9845058686663371201556 : Rat) / 86775099898966758994275)
def q11EdgeS000G032082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082E0LogP1 : Rat := ((22597880012389899009 : Rat) / 876516160595623828225)
def q11EdgeS000G032082E0LogP2 : Rat := ((510664181054370902188511437453219182081 : Rat) / 768280579785293421795320976749404306650625)
def q11EdgeS000G032082E0LogP3 : Rat := ((11539927890092024753925065458339226480451394107925172457729 : Rat) / 673410344053585234627934064952475877716994696215547090088890625)
def q11EdgeS000G032082E0LogP4 : Rat := ((260777905811931305475610796637154476680600262839571381909515547800170631490561 : Rat) / 590255049275226611180286597330759660119009242844981221805813546846503989605812890625)
def q11EdgeS000G032082E0LogP5 : Rat := ((5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049 : Rat) / 517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625)
def q11EdgeS000G032082E0LogP6 : Rat := ((133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441 : Rat) / 453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625)
theorem q11EdgeS000G032082E0LogH6_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 6 0 = q11EdgeS000G032082E0LogH6 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082E0LogH5_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 5 1 = q11EdgeS000G032082E0LogH5 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22597880012389899009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 876516160595623828225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH6)) = q11EdgeS000G032082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 5 0 q11EdgeS000G032082E0LogH6 q11EdgeS000G032082E0LogH5 q11EdgeS000G032082E0LogH6_exact hBridge32
theorem q11EdgeS000G032082E0LogH4_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 4 2 = q11EdgeS000G032082E0LogH4 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH4 = N3.frac (9845058686663371201556) (86775099898966758994275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9641677766551862110475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22597880012389899009 : Int) * (1 : Int) * (9641677766551862110475 : Int) = (22597880012389899009 : Int) * 876516160595623828225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH5) = N3.frac (22597880012389899009) (9641677766551862110475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9641677766551862110475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86775099898966758994275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9641677766551862110475 + (22597880012389899009 : Int) * 9) * (86775099898966758994275 : Int) = (9845058686663371201556 : Int) * 9 * 9641677766551862110475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH5)) = N3.frac (9845058686663371201556) (86775099898966758994275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86775099898966758994275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86775099898966758994275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9845058686663371201556 : Int) * 86775099898966758994275 = (9845058686663371201556 : Int) * 86775099898966758994275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH5)) = q11EdgeS000G032082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 4 1 q11EdgeS000G032082E0LogH5 q11EdgeS000G032082E0LogH4 q11EdgeS000G032082E0LogH5_exact hBridge32
theorem q11EdgeS000G032082E0LogH3_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 3 3 = q11EdgeS000G032082E0LogH3 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH3 = N3.frac (8624124398128570997494707357524259013779767) (59157604643467593478239715209704131612098125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E0LogH4 = N3.frac (9845058686663371201556) (86775099898966758994275) := rfl
  have hInt19 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86775099898966758994275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8451086377638227639748530744243447373156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22597880012389899009 : Int) * (9845058686663371201556 : Int) * (8451086377638227639748530744243447373156875 : Int) = (24719717212906193963739516182973091517556 : Int) * 876516160595623828225 * 86775099898966758994275 := rfl
  have hBridge23 : ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH4) = N3.frac (24719717212906193963739516182973091517556) (8451086377638227639748530744243447373156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8451086377638227639748530744243447373156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59157604643467593478239715209704131612098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8451086377638227639748530744243447373156875 + (24719717212906193963739516182973091517556 : Int) * 7) * (59157604643467593478239715209704131612098125 : Int) = (8624124398128570997494707357524259013779767 : Int) * 7 * 8451086377638227639748530744243447373156875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH4)) = N3.frac (8624124398128570997494707357524259013779767) (59157604643467593478239715209704131612098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59157604643467593478239715209704131612098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59157604643467593478239715209704131612098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8624124398128570997494707357524259013779767 : Int) * 59157604643467593478239715209704131612098125 = (8624124398128570997494707357524259013779767 : Int) * 59157604643467593478239715209704131612098125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH4)) = q11EdgeS000G032082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 3 2 q11EdgeS000G032082E0LogH4 q11EdgeS000G032082E0LogH3 q11EdgeS000G032082E0LogH4_exact hBridge32
theorem q11EdgeS000G032082E0LogH2_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 2 4 = q11EdgeS000G032082E0LogH2 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH2 = N3.frac (10565406226786046315576916201025024635295766668261674439866466528) (51852596492126063066350923001340642584208591608597125936844578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E0LogH3 = N3.frac (8624124398128570997494707357524259013779767) (59157604643467593478239715209704131612098125) := rfl
  have hInt19 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59157604643467593478239715209704131612098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51852596492126063066350923001340642584208591608597125936844578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22597880012389899009 : Int) * (8624124398128570997494707357524259013779767 : Int) * (51852596492126063066350923001340642584208591608597125936844578125 : Int) = (194886928360833702306731600756896118454048346542249252497550903 : Int) * 876516160595623828225 * 59157604643467593478239715209704131612098125 := rfl
  have hBridge23 : ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH3) = N3.frac (194886928360833702306731600756896118454048346542249252497550903) (51852596492126063066350923001340642584208591608597125936844578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51852596492126063066350923001340642584208591608597125936844578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51852596492126063066350923001340642584208591608597125936844578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51852596492126063066350923001340642584208591608597125936844578125 + (194886928360833702306731600756896118454048346542249252497550903 : Int) * 5) * (51852596492126063066350923001340642584208591608597125936844578125 : Int) = (10565406226786046315576916201025024635295766668261674439866466528 : Int) * 5 * 51852596492126063066350923001340642584208591608597125936844578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH3)) = N3.frac (10565406226786046315576916201025024635295766668261674439866466528) (51852596492126063066350923001340642584208591608597125936844578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51852596492126063066350923001340642584208591608597125936844578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51852596492126063066350923001340642584208591608597125936844578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10565406226786046315576916201025024635295766668261674439866466528 : Int) * 51852596492126063066350923001340642584208591608597125936844578125 = (10565406226786046315576916201025024635295766668261674439866466528 : Int) * 51852596492126063066350923001340642584208591608597125936844578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH3)) = q11EdgeS000G032082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 2 3 q11EdgeS000G032082E0LogH3 q11EdgeS000G032082E0LogH2 q11EdgeS000G032082E0LogH3_exact hBridge32
theorem q11EdgeS000G032082E0LogH1_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 1 5 = q11EdgeS000G032082E0LogH1 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH1 = N3.frac (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381) (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E0LogH2 = N3.frac (10565406226786046315576916201025024635295766668261674439866466528) (51852596492126063066350923001340642584208591608597125936844578125) := rfl
  have hInt19 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51852596492126063066350923001340642584208591608597125936844578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45449638794192449060882067994468493829163711699063554079047643107180807199647592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22597880012389899009 : Int) * (10565406226786046315576916201025024635295766668261674439866466528 : Int) * (45449638794192449060882067994468493829163711699063554079047643107180807199647592578125 : Int) = (238755782195068176452788147581213919007813497190428733456160178518942803727598870752 : Int) * 876516160595623828225 * 51852596492126063066350923001340642584208591608597125936844578125 := rfl
  have hBridge23 : ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH2) = N3.frac (238755782195068176452788147581213919007813497190428733456160178518942803727598870752) (45449638794192449060882067994468493829163711699063554079047643107180807199647592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45449638794192449060882067994468493829163711699063554079047643107180807199647592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45449638794192449060882067994468493829163711699063554079047643107180807199647592578125 + (238755782195068176452788147581213919007813497190428733456160178518942803727598870752 : Int) * 3) * (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 : Int) = (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381 : Int) * 3 * 45449638794192449060882067994468493829163711699063554079047643107180807199647592578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH2)) = N3.frac (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381) (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381 : Int) * 136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 = (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381 : Int) * 136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH2)) = q11EdgeS000G032082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 1 4 q11EdgeS000G032082E0LogH2 q11EdgeS000G032082E0LogH1 q11EdgeS000G032082E0LogH2_exact hBridge32
theorem q11EdgeS000G032082E0LogH0_exact : hsum (q11EdgeS000G032082E0LogY ^ 2) 0 6 = q11EdgeS000G032082E0LogH0 := by
  have hBridge1 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt2 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge6 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge8 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E0LogH0 = N3.frac (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268) (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E0LogH1 = N3.frac (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381) (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375) := rfl
  have hInt19 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22597880012389899009 : Int) * (46165906140777653590240432437212135586187152190634840279416123642737635610830389190381 : Int) * (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) = (347750535877515812419010176023764200148644338722592358489563606267519691479016112259719180325661954744143 : Int) * 876516160595623828225 * 136348916382577347182646203983405481487491135097190662237142929321542421598942777734375 := rfl
  have hBridge23 : ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH1) = N3.frac (347750535877515812419010176023764200148644338722592358489563606267519691479016112259719180325661954744143) (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 + (347750535877515812419010176023764200148644338722592358489563606267519691479016112259719180325661954744143 : Int) * 1) * (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) = (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268 : Int) * 1 * 39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH1)) = N3.frac (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268) (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268 : Int) * 39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 = (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268 : Int) * 39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082E0LogY ^ 2) * q11EdgeS000G032082E0LogH1)) = q11EdgeS000G032082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 0 5 q11EdgeS000G032082E0LogH1 q11EdgeS000G032082E0LogH0 q11EdgeS000G032082E0LogH1_exact hBridge32
theorem q11EdgeS000G032082E0LogP0_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082E0LogP0 := by
  have hBridge1 : q11EdgeS000G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082E0LogP1_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082E0LogP1 := by
  have hBridge1 : q11EdgeS000G032082E0LogP1 = N3.frac (22597880012389899009) (876516160595623828225) := rfl
  have hBridge2 : q11EdgeS000G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt4 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge8 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge10 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22597880012389899009 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 1 * 876516160595623828225 := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogP0 * (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22597880012389899009 : Int) * 876516160595623828225 = (22597880012389899009 : Int) * 876516160595623828225 := rfl
  have hBridge19 : (q11EdgeS000G032082E0LogP0 * (q11EdgeS000G032082E0LogY ^ 2)) = q11EdgeS000G032082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 0 q11EdgeS000G032082E0LogP0 q11EdgeS000G032082E0LogP1 q11EdgeS000G032082E0LogP0_exact hBridge19
theorem q11EdgeS000G032082E0LogP2_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082E0LogP2 := by
  have hBridge1 : q11EdgeS000G032082E0LogP2 = N3.frac (510664181054370902188511437453219182081) (768280579785293421795320976749404306650625) := rfl
  have hBridge2 : q11EdgeS000G032082E0LogP1 = N3.frac (22597880012389899009) (876516160595623828225) := rfl
  have hBridge3 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt4 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge8 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge10 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge9.trans hBridge8
  have hInt11 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (768280579785293421795320976749404306650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22597880012389899009 : Int) * (22597880012389899009 : Int) * (768280579785293421795320976749404306650625 : Int) = (510664181054370902188511437453219182081 : Int) * 876516160595623828225 * 876516160595623828225 := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogP1 * (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (510664181054370902188511437453219182081) (768280579785293421795320976749404306650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (768280579785293421795320976749404306650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (768280579785293421795320976749404306650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (510664181054370902188511437453219182081 : Int) * 768280579785293421795320976749404306650625 = (510664181054370902188511437453219182081 : Int) * 768280579785293421795320976749404306650625 := rfl
  have hBridge19 : (q11EdgeS000G032082E0LogP1 * (q11EdgeS000G032082E0LogY ^ 2)) = q11EdgeS000G032082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 1 q11EdgeS000G032082E0LogP1 q11EdgeS000G032082E0LogP2 q11EdgeS000G032082E0LogP1_exact hBridge19
theorem q11EdgeS000G032082E0LogP3_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082E0LogP3 := by
  have hBridge1 : q11EdgeS000G032082E0LogP3 = N3.frac (11539927890092024753925065458339226480451394107925172457729) (673410344053585234627934064952475877716994696215547090088890625) := rfl
  have hBridge2 : q11EdgeS000G032082E0LogP2 = N3.frac (510664181054370902188511437453219182081) (768280579785293421795320976749404306650625) := rfl
  have hBridge3 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt4 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge8 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge10 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge9.trans hBridge8
  have hInt11 : (768280579785293421795320976749404306650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673410344053585234627934064952475877716994696215547090088890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (510664181054370902188511437453219182081 : Int) * (22597880012389899009 : Int) * (673410344053585234627934064952475877716994696215547090088890625 : Int) = (11539927890092024753925065458339226480451394107925172457729 : Int) * 768280579785293421795320976749404306650625 * 876516160595623828225 := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogP2 * (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (11539927890092024753925065458339226480451394107925172457729) (673410344053585234627934064952475877716994696215547090088890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673410344053585234627934064952475877716994696215547090088890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673410344053585234627934064952475877716994696215547090088890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11539927890092024753925065458339226480451394107925172457729 : Int) * 673410344053585234627934064952475877716994696215547090088890625 = (11539927890092024753925065458339226480451394107925172457729 : Int) * 673410344053585234627934064952475877716994696215547090088890625 := rfl
  have hBridge19 : (q11EdgeS000G032082E0LogP2 * (q11EdgeS000G032082E0LogY ^ 2)) = q11EdgeS000G032082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 2 q11EdgeS000G032082E0LogP2 q11EdgeS000G032082E0LogP3 q11EdgeS000G032082E0LogP2_exact hBridge19
theorem q11EdgeS000G032082E0LogP4_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082E0LogP4 := by
  have hBridge1 : q11EdgeS000G032082E0LogP4 = N3.frac (260777905811931305475610796637154476680600262839571381909515547800170631490561) (590255049275226611180286597330759660119009242844981221805813546846503989605812890625) := rfl
  have hBridge2 : q11EdgeS000G032082E0LogP3 = N3.frac (11539927890092024753925065458339226480451394107925172457729) (673410344053585234627934064952475877716994696215547090088890625) := rfl
  have hBridge3 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt4 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge8 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge10 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge9.trans hBridge8
  have hInt11 : (673410344053585234627934064952475877716994696215547090088890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (590255049275226611180286597330759660119009242844981221805813546846503989605812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11539927890092024753925065458339226480451394107925172457729 : Int) * (22597880012389899009 : Int) * (590255049275226611180286597330759660119009242844981221805813546846503989605812890625 : Int) = (260777905811931305475610796637154476680600262839571381909515547800170631490561 : Int) * 673410344053585234627934064952475877716994696215547090088890625 * 876516160595623828225 := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogP3 * (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (260777905811931305475610796637154476680600262839571381909515547800170631490561) (590255049275226611180286597330759660119009242844981221805813546846503989605812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590255049275226611180286597330759660119009242844981221805813546846503989605812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590255049275226611180286597330759660119009242844981221805813546846503989605812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260777905811931305475610796637154476680600262839571381909515547800170631490561 : Int) * 590255049275226611180286597330759660119009242844981221805813546846503989605812890625 = (260777905811931305475610796637154476680600262839571381909515547800170631490561 : Int) * 590255049275226611180286597330759660119009242844981221805813546846503989605812890625 := rfl
  have hBridge19 : (q11EdgeS000G032082E0LogP3 * (q11EdgeS000G032082E0LogY ^ 2)) = q11EdgeS000G032082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 3 q11EdgeS000G032082E0LogP3 q11EdgeS000G032082E0LogP4 q11EdgeS000G032082E0LogP3_exact hBridge19
theorem q11EdgeS000G032082E0LogP5_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082E0LogP5 := by
  have hBridge1 : q11EdgeS000G032082E0LogP5 = N3.frac (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049) (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625) := rfl
  have hBridge2 : q11EdgeS000G032082E0LogP4 = N3.frac (260777905811931305475610796637154476680600262839571381909515547800170631490561) (590255049275226611180286597330759660119009242844981221805813546846503989605812890625) := rfl
  have hBridge3 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt4 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge8 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge10 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge9.trans hBridge8
  have hInt11 : (590255049275226611180286597330759660119009242844981221805813546846503989605812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260777905811931305475610796637154476680600262839571381909515547800170631490561 : Int) * (22597880012389899009 : Int) * (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 : Int) = (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049 : Int) * 590255049275226611180286597330759660119009242844981221805813546846503989605812890625 * 876516160595623828225 := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogP4 * (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049) (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049 : Int) * 517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 = (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049 : Int) * 517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 := rfl
  have hBridge19 : (q11EdgeS000G032082E0LogP4 * (q11EdgeS000G032082E0LogY ^ 2)) = q11EdgeS000G032082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 4 q11EdgeS000G032082E0LogP4 q11EdgeS000G032082E0LogP5 q11EdgeS000G032082E0LogP4_exact hBridge19
theorem q11EdgeS000G032082E0LogP6_exact : (q11EdgeS000G032082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082E0LogP6 := by
  have hBridge1 : q11EdgeS000G032082E0LogP6 = N3.frac (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441) (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625) := rfl
  have hBridge2 : q11EdgeS000G032082E0LogP5 = N3.frac (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049) (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625) := rfl
  have hBridge3 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hInt4 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge8 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge10 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge9.trans hBridge8
  have hInt11 : (517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5893027825420338126169538731199166888415383850821976145906548198027987123307344847815805926754049 : Int) * (22597880012389899009 : Int) * (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 : Int) = (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441 : Int) * 517368089562902384440004361797419595925225259850474560126826361318094298727247111315874882627115712890625 * 876516160595623828225 := rfl
  have hBridge15 : (q11EdgeS000G032082E0LogP5 * (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441) (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441 : Int) * 453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 = (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441 : Int) * 453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 := rfl
  have hBridge19 : (q11EdgeS000G032082E0LogP5 * (q11EdgeS000G032082E0LogY ^ 2)) = q11EdgeS000G032082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0LogY ^ 2) 5 q11EdgeS000G032082E0LogP5 q11EdgeS000G032082E0LogP6 q11EdgeS000G032082E0LogP5_exact hBridge19
def q11EdgeS000G032082E0LogPositive : QI := ⟨((965099671219 : Rat) / 549755813888), ((1930199342653 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082E0LogPositive_exact : logPos q11EdgeS000G032082E0LogArgument q11EdgeS000G032082E0LogK = q11EdgeS000G032082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082E0LogArgument q11EdgeS000G032082E0LogK q11EdgeS000G032082E0LogDown q11EdgeS000G032082E0LogUp q11EdgeS000G032082E0LogY q11EdgeS000G032082E0LogH0 q11EdgeS000G032082E0LogP6 q11EdgeS000G032082E0LogPositive
    q11EdgeS000G032082E0LogDown_exact q11EdgeS000G032082E0LogUp_exact q11EdgeS000G032082E0LogY_exact q11EdgeS000G032082E0LogH0_exact q11EdgeS000G032082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0LogDown = N3.frac (12426146431) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G032082E0LogUp = N3.frac (795273371585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082E0LogY = N3.frac (-4753722753) (29606015615) := rfl
  have hBridge7 : q11EdgeS000G032082E0LogH0 = N3.frac (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268) (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125) := rfl
  have hBridge8 : q11EdgeS000G032082E0LogP6 = N3.frac (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441) (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12426146431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12426146430 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (29606015615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29606015614 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4753722753 : Int) * 1 < (0 : Int) * 29606015615 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4753722752 rfl
  have hBridge16 : q11EdgeS000G032082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082E0LogY) = N3.frac (4753722753) (29606015615) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4753722753) (29606015615))
  have hInt18 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4753722753 : Int) * (40185093432220999414299346034425073086390989347209133488255193427760780693477043683582085142613571847322268 : Int) * (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) = (-191028792980179828240154474796866791204464780714008674912532971267962485023624941241819090685625386377216107515163804 : Int) * 29606015615 * 39837342896343483601880335858401308886242345008486541129765629821493261001998027571322365962287909892578125 := rfl
  have hBridge22 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0) = N3.frac (-191028792980179828240154474796866791204464780714008674912532971267962485023624941241819090685625386377216107515163804) (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-191028792980179828240154474796866791204464780714008674912532971267962485023624941241819090685625386377216107515163804 : Int) * (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) = (-382057585960359656480308949593733582408929561428017349825065942535924970047249882483638181371250772754432215030327608 : Int) * 1 * 1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) = N3.frac (-382057585960359656480308949593733582408929561428017349825065942535924970047249882483638181371250772754432215030327608) (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13425780117822053584653114908530254607912806348013430633375126845994450027896439602168453857526161885853108167763287620529374613037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4753722753 : Int) * (133169935708523770148788968260863914336055909627216296261712473478841870579402275402890277168451098482546318291837441 : Int) * (13425780117822053584653114908530254607912806348013430633375126845994450027896439602168453857526161885853108167763287620529374613037109375 : Int) = (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * 29606015615 * 453481491478368038571106958748060992938607093550755415737665003795021812086429908551152868718304291344038331101964043212890625 := rfl
  have hBridge32 : ((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) = N3.frac (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073) (13425780117822053584653114908530254607912806348013430633375126845994450027896439602168453857526161885853108167763287620529374613037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (29606015615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4753722753 : Int) * (-4753722753 : Int) * (876516160595623828225 : Int) = (22597880012389899009 : Int) * 29606015615 * 29606015615 := rfl
  have hBridge37 : (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) = N3.frac (22597880012389899009) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082E0LogY ^ 2) = (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogY) := pow_two q11EdgeS000G032082E0LogY
  have hBridge39 : (q11EdgeS000G032082E0LogY ^ 2) = N3.frac (22597880012389899009) (876516160595623828225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 876516160595623828225 - (22597880012389899009 : Int) * 1) * (876516160595623828225 : Int) = (853918280583233929216 : Int) * 1 * 876516160595623828225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2)) = N3.frac (853918280583233929216) (876516160595623828225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13425780117822053584653114908530254607912806348013430633375126845994450027896439602168453857526161885853108167763287620529374613037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (876516160595623828225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13079643695227054780612494914856611994206000895992785645263147832143993199330532805103050481217840509146368145964295571007078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (853918280583233929216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * 876516160595623828225 * (13079643695227054780612494914856611994206000895992785645263147832143993199330532805103050481217840509146368145964295571007078400000000000 : Int) = (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * 13425780117822053584653114908530254607912806348013430633375126845994450027896439602168453857526161885853108167763287620529374613037109375 * (853918280583233929216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))) = N3.frac (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073) (13079643695227054780612494914856611994206000895992785645263147832143993199330532805103050481217840509146368145964295571007078400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13079643695227054780612494914856611994206000895992785645263147832143993199330532805103050481217840509146368145964295571007078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * (6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 : Int) = (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * 1 * 13079643695227054780612494914856611994206000895992785645263147832143993199330532805103050481217840509146368145964295571007078400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2)))) = N3.frac (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073) (6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G032082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G032082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795273371585 : Int) * 17179869184 - (12426146431 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS000G032082E0LogUp - q11EdgeS000G032082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795273371584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12426146431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (795273371584 : Int) = (1 : Int) * 1099511627776 * (12426146431 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082E0LogUp - q11EdgeS000G032082E0LogDown) / q11EdgeS000G032082E0LogDown) = N3.frac (1) (795273371584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (100713256453248321810716210844395912355386206899144449468526238307508747634845102599293488705377371920427034723925075896754503680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-382057585960359656480308949593733582408929561428017349825065942535924970047249882483638181371250772754432215030327608 : Int) * 6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 - (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * 1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875) * (100713256453248321810716210844395912355386206899144449468526238307508747634845102599293488705377371920427034723925075896754503680000000000 : Int) = (-32624595698454156791204263119366287340186211076407523311376832318506878844305219419466252913208758056204459214547724653374673498624783657 : Int) * 1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 * 6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) = N3.frac (-32624595698454156791204263119366287340186211076407523311376832318506878844305219419466252913208758056204459214547724653374673498624783657) (100713256453248321810716210844395912355386206899144449468526238307508747634845102599293488705377371920427034723925075896754503680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (100713256453248321810716210844395912355386206899144449468526238307508747634845102599293488705377371920427034723925075896754503680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32624595698454156791204263119366287340186211076407523311376832318506878844305219419466252913208758056204459214547724653374673498624783657 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 100713256453248321810716210844395912355386206899144449468526238307508747634845102599293488705377371920427034723925075896754503680000000000) * (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 : Int) = (8632945975013926667900901050536205282262321789334387892574892910584093849473224153200640911609339891959905915263960956922337989396987864773320091 : Int) * 100713256453248321810716210844395912355386206899144449468526238307508747634845102599293488705377371920427034723925075896754503680000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogK : Rat) * L2.lo)) = N3.frac (8632945975013926667900901050536205282262321789334387892574892910584093849473224153200640911609339891959905915263960956922337989396987864773320091) (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-382057585960359656480308949593733582408929561428017349825065942535924970047249882483638181371250772754432215030327608 : Int) * 6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 + (633052953393156622197640313817063629015951865875009855591691427920279664262385889722691752538142400624324206640287737458995073 : Int) * 1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875) * (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 : Int) = (-163122978394780629133475195778394828373103256513581029212132643831413914321803028800923837548749260390148366376592695444269055924438677043 : Int) * 1179424995849254501920765666785273579822529124995469844205180977785439147842424150475770492878240361405380941357421875 * 6539821847613527390306247457428305997103000447996392822631573916071996599665266402551525240608920254573184072982147785503539200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) = N3.frac (-163122978394780629133475195778394828373103256513581029212132643831413914321803028800923837548749260390148366376592695444269055924438677043) (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795273371584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-163122978394780629133475195778394828373103256513581029212132643831413914321803028800923837548749260390148366376592695444269055924438677043 : Int) * 795273371584 + (1 : Int) * 503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000) * (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 : Int) = (-163122978394147430160318010299428521157837958578612203202649763940286980895134308345301172462792508251734135968809778976575078324438677043 : Int) * 503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 * 795273371584 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogUp - q11EdgeS000G032082E0LogDown) / q11EdgeS000G032082E0LogDown)) = N3.frac (-163122978394147430160318010299428521157837958578612203202649763940286980895134308345301172462792508251734135968809778976575078324438677043) (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-163122978394147430160318010299428521157837958578612203202649763940286980895134308345301172462792508251734135968809778976575078324438677043 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000) * (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 : Int) = (8632945975972162544826819059756924426503081945253248752336271726558064357953885113421761256509476206103241485913467840409688523474567136066789989 : Int) * 503566282266241609053581054221979561776931034495722247342631191537543738174225512996467443526886859602135173619625379483772518400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogUp - q11EdgeS000G032082E0LogDown) / q11EdgeS000G032082E0LogDown)) + ((q11EdgeS000G032082E0LogK : Rat) * L2.hi)) = N3.frac (8632945975972162544826819059756924426503081945253248752336271726558064357953885113421761256509476206103241485913467840409688523474567136066789989) (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930199342438 : Int) * 4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 ≤ (8632945975013926667900901050536205282262321789334387892574892910584093849473224153200640911609339891959905915263960956922337989396987864773320091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3034483322344210003267466228314642090980467565787208666572947235886211686533598889187285948218026048283838296065351421360547868231742511294447616 rfl
  have hInt115 : (8632945975013926667900901050536205282262321789334387892574892910584093849473224153200640911609339891959905915263960956922337989396987864773320091 : Int) * 1099511627776 < ((1930199342438 : Int)+1) * 4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883156152912055710146411254321877066997374567960078905132435493972613881574072136168841429974228440018263008813802675160668131768257488705552383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogK : Rat) * L2.lo))) = N3.frac (1930199342438) 1099511627776 := root129_rdn_cert (1930199342438 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930199342653 : Int)-1) * 4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 < (8632945975972162544826819059756924426503081945253248752336271726558064357953885113421761256509476206103241485913467840409688523474567136066789989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4251124449682256614083968493583476965672515839756149211324907671487485100591214778515445943103349818675322086819935994962467113790739060531134463 rfl
  have hInt119 : (8632945975972162544826819059756924426503081945253248752336271726558064357953885113421761256509476206103241485913467840409688523474567136066789989 : Int) * 1099511627776 ≤ (1930199342653 : Int) * 4917639475256265713413877482636519157977842133747287571705382729858825568107671025356127378192254488302101304879154096521216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666515025574009099329908989053042192305326293991138360380475058371340467516456246840681435088904669626779218059218101558748886209260939468865536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogUp - q11EdgeS000G032082E0LogDown) / q11EdgeS000G032082E0LogDown)) + ((q11EdgeS000G032082E0LogK : Rat) * L2.hi))) = N3.frac (1930199342653) 1099511627776 := root129_rup_cert (1930199342653 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082E0LogPositive.lo = N3.frac (965099671219) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G032082E0LogPositive.hi = N3.frac (1930199342653) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930199342438 : Int) * 549755813888 = (965099671219 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogK : Rat) * L2.lo))) = q11EdgeS000G032082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930199342653 : Int) * 1099511627776 = (1930199342653 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082E0LogY * q11EdgeS000G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E0LogY) * q11EdgeS000G032082E0LogP6) / ((1 : Rat) - (q11EdgeS000G032082E0LogY ^ 2))))) + ((q11EdgeS000G032082E0LogUp - q11EdgeS000G032082E0LogDown) / q11EdgeS000G032082E0LogDown)) + ((q11EdgeS000G032082E0LogK : Rat) * L2.hi))) = q11EdgeS000G032082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082E0LogValue : QI := ⟨((965099671219 : Rat) / 549755813888), ((1930199342653 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082E0LogValue_exact : logI q11EdgeS000G032082E0LogArgument = q11EdgeS000G032082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082E0LogArgument q11EdgeS000G032082E0LogK q11EdgeS000G032082E0LogPositive q11EdgeS000G032082E0LogValue q11EdgeS000G032082E0LogK_exact q11EdgeS000G032082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0LogArgument = N3.frac (32932640907244371486212584771204) (5691411108538396866567844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5691411108538396866567844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5691411108538396866567844140624 rfl
  have hInt7 : (0 : Int) * 5691411108538396866567844140625 < (32932640907244371486212584771204 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32932640907244371486212584771203 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082E0LogPositive.lo = N3.frac (965099671219) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G032082E0LogPositive.hi = N3.frac (1930199342653) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082E0LogValue.lo = N3.frac (965099671219) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G032082E0LogValue.hi = N3.frac (1930199342653) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965099671219 : Int) * 549755813888 = (965099671219 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G032082E0LogPositive.lo = q11EdgeS000G032082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930199342653 : Int) * 1099511627776 = (1930199342653 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082E0LogPositive.hi = q11EdgeS000G032082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082E0AtanMagnitude : Rat := ((2868541040836724 : Rat) / 68062646484375)
def q11EdgeS000G032082E0AtanReduced : Rat := ((68062646484375 : Rat) / 2868541040836724)
def q11EdgeS000G032082E0AtanRatio : Rat := ((68062646484375 : Rat) / 2868541040836724)
def q11EdgeS000G032082E0AtanDown : Rat := ((13044204381 : Rat) / 549755813888)
def q11EdgeS000G032082E0AtanUp : Rat := ((26088408763 : Rat) / 1099511627776)
def q11EdgeS000G032082E0AtanIndex : Nat := 0
theorem q11EdgeS000G032082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082E0AtanArgument = q11EdgeS000G032082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082E0AtanArgument = N3.frac (2868541040836724) (68062646484375) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt5 : (0 : Int) * 68062646484375 ≤ (2868541040836724 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2868541040836724 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082E0AtanMagnitude = N3.frac (2868541040836724) (68062646484375) := rfl
  have hInt8 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2868541040836724 : Int) * 68062646484375 = (2868541040836724 : Int) * 68062646484375 := rfl
  have hBridge11 : q11EdgeS000G032082E0AtanArgument = q11EdgeS000G032082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082E0AtanMagnitude = q11EdgeS000G032082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G032082E0AtanMagnitude = N3.frac (2868541040836724) (68062646484375) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt5 : (1 : Int) * 68062646484375 < (2868541040836724 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2800478394352348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 68062646484375 * (2868541040836724 : Int) = (68062646484375 : Int) * 1 * (2868541040836724 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082E0AtanMagnitude) = N3.frac (68062646484375) (2868541040836724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082E0AtanReduced = N3.frac (68062646484375) (2868541040836724) := rfl
  have hInt14 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68062646484375 : Int) * 2868541040836724 = (68062646484375 : Int) * 2868541040836724 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082E0AtanMagnitude) = q11EdgeS000G032082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082E0AtanIndex_exact : atIdx q11EdgeS000G032082E0AtanReduced = q11EdgeS000G032082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G032082E0AtanReduced = N3.frac (68062646484375) (2868541040836724) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2868541040836724 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2868541040836723 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (68062646484375 : Int) * 8 < (1 : Int) * 2868541040836724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2324039868961723 rfl
  have hBridge13 : q11EdgeS000G032082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082E0AtanIndex]
theorem q11EdgeS000G032082E0AtanRatio_exact : (q11EdgeS000G032082E0AtanReduced - (q11EdgeS000G032082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082E0AtanReduced * ((q11EdgeS000G032082E0AtanIndex : Rat) / 4)) = q11EdgeS000G032082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G032082E0AtanReduced = N3.frac (68062646484375) (2868541040836724) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68062646484375 : Int) * 1 - (0 : Int) * 2868541040836724) * (2868541040836724 : Int) = (68062646484375 : Int) * 2868541040836724 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082E0AtanReduced - ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (68062646484375) (2868541040836724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68062646484375 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2868541040836724 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082E0AtanReduced * ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082E0AtanReduced * ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68062646484375 : Int) * 1 * (2868541040836724 : Int) = (68062646484375 : Int) * 2868541040836724 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082E0AtanReduced - ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082E0AtanReduced * ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (68062646484375) (2868541040836724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082E0AtanRatio = N3.frac (68062646484375) (2868541040836724) := rfl
  have hInt35 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2868541040836724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (68062646484375 : Int) * 2868541040836724 = (68062646484375 : Int) * 2868541040836724 := rfl
  have hBridge38 : ((q11EdgeS000G032082E0AtanReduced - ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082E0AtanReduced * ((q11EdgeS000G032082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082E0AtanDown_exact : rdn q11EdgeS000G032082E0AtanRatio = q11EdgeS000G032082E0AtanDown := by
  have hBridge1 : q11EdgeS000G032082E0AtanRatio = N3.frac (68062646484375) (2868541040836724) := rfl
  have hInt2 : 0 < (2868541040836724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26088408762 : Int) * 2868541040836724 ≤ (68062646484375 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2856209787024312 rfl
  have hInt4 : (68062646484375 : Int) * 1099511627776 < ((26088408762 : Int)+1) * 2868541040836724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12331253812411 rfl
  have hBridge5 : (rdn q11EdgeS000G032082E0AtanRatio) = N3.frac (26088408762) 1099511627776 := root129_rdn_cert (26088408762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26088408762 : Int) * 549755813888 = (13044204381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082E0AtanRatio) = q11EdgeS000G032082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082E0AtanUp_exact : rup q11EdgeS000G032082E0AtanRatio = q11EdgeS000G032082E0AtanUp := by
  have hBridge1 : q11EdgeS000G032082E0AtanRatio = N3.frac (68062646484375) (2868541040836724) := rfl
  have hInt2 : 0 < (2868541040836724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26088408763 : Int)-1) * 2868541040836724 < (68062646484375 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2856209787024311 rfl
  have hInt4 : (68062646484375 : Int) * 1099511627776 ≤ (26088408763 : Int) * 2868541040836724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12331253812412 rfl
  have hBridge5 : (rup q11EdgeS000G032082E0AtanRatio) = N3.frac (26088408763) 1099511627776 := root129_rup_cert (26088408763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082E0AtanUp = N3.frac (26088408763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26088408763 : Int) * 1099511627776 = (26088408763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082E0AtanRatio) = q11EdgeS000G032082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082E0AtanH0 : Rat := ((970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G032082E0AtanH1 : Rat := ((3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G032082E0AtanH2 : Rat := ((2124883423970266192315660088802157661830744407567425617883127920314059413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G032082E0AtanH3 : Rat := ((1004342608322383488965764050711795073806846571191 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G032082E0AtanH4 : Rat := ((3323014642528830534103535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082E0AtanP1 : Rat := ((170151267933299593161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082E0AtanP2 : Rat := ((28951453979309506404905500568488117971921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082E0AtanP3 : Rat := ((4926126603092084520248262776395500962588843293963441721632281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082E0AtanP4 : Rat := ((838186687516076253316750473319761697811152648947284388190057206256768270144430241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082E0AtanP5 : Rat := ((142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082E0AtanP6 : Rat := ((24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082E0AtanH6_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 6 0 = q11EdgeS000G032082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082E0AtanH5_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 5 1 = q11EdgeS000G032082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-170151267933299593161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH6)) = q11EdgeS000G032082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E0AtanDown ^ 2) 5 0 q11EdgeS000G032082E0AtanH6 q11EdgeS000G032082E0AtanH5 q11EdgeS000G032082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_400b990f1dd4676d : q11EdgeS000G032082E0AtanH4 = N3.frac (3323014642528830534103535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanH4_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 4 2 = q11EdgeS000G032082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH4 = N3.frac (3323014642528830534103535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_400b990f1dd4676d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-170151267933299593161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-170151267933299593161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH5) = N3.frac (-170151267933299593161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-170151267933299593161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323014642528830534103535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH5)) = N3.frac (3323014642528830534103535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323014642528830534103535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323014642528830534103535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH5)) = q11EdgeS000G032082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E0AtanDown ^ 2) 4 1 q11EdgeS000G032082E0AtanH5 q11EdgeS000G032082E0AtanH4 q11EdgeS000G032082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab2db8329bbb2fae : q11EdgeS000G032082E0AtanH3 = N3.frac (1004342608322383488965764050711795073806846571191) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanH3_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 3 3 = q11EdgeS000G032082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH3 = N3.frac (1004342608322383488965764050711795073806846571191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab2db8329bbb2fae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E0AtanH4 = N3.frac (3323014642528830534103535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_400b990f1dd4676d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-170151267933299593161 : Int) * (3323014642528830534103535 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-62823906087466757038467397235643172372436015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH4) = N3.frac (-62823906087466757038467397235643172372436015) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-62823906087466757038467397235643172372436015 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004342608322383488965764050711795073806846571191 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH4)) = N3.frac (1004342608322383488965764050711795073806846571191) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004342608322383488965764050711795073806846571191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004342608322383488965764050711795073806846571191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH4)) = q11EdgeS000G032082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E0AtanDown ^ 2) 3 2 q11EdgeS000G032082E0AtanH4 q11EdgeS000G032082E0AtanH3 q11EdgeS000G032082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8b8511ed6efc7b8d : q11EdgeS000G032082E0AtanH2 = N3.frac (2124883423970266192315660088802157661830744407567425617883127920314059413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanH2_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 2 4 = q11EdgeS000G032082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH2 = N3.frac (2124883423970266192315660088802157661830744407567425617883127920314059413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8b8511ed6efc7b8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E0AtanH3 = N3.frac (1004342608322383488965764050711795073806846571191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab2db8329bbb2fae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-170151267933299593161 : Int) * (1004342608322383488965764050711795073806846571191 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-170890168245490842848943355833235504839431172210688221385908123224751 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH3) = N3.frac (-170890168245490842848943355833235504839431172210688221385908123224751) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-170890168245490842848943355833235504839431172210688221385908123224751 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124883423970266192315660088802157661830744407567425617883127920314059413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH3)) = N3.frac (2124883423970266192315660088802157661830744407567425617883127920314059413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124883423970266192315660088802157661830744407567425617883127920314059413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124883423970266192315660088802157661830744407567425617883127920314059413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH3)) = q11EdgeS000G032082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E0AtanDown ^ 2) 2 3 q11EdgeS000G032082E0AtanH3 q11EdgeS000G032082E0AtanH2 q11EdgeS000G032082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb224e729af645b0 : q11EdgeS000G032082E0AtanH1 = N3.frac (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanH1_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 1 5 = q11EdgeS000G032082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH1 = N3.frac (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb224e729af645b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E0AtanH2 = N3.frac (2124883423970266192315660088802157661830744407567425617883127920314059413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8b8511ed6efc7b8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-170151267933299593161 : Int) * (2124883423970266192315660088802157661830744407567425617883127920314059413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-361551608798991798055777340700097783862477578106374630835526372410964581110457948501282474493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH2) = N3.frac (-361551608798991798055777340700097783862477578106374630835526372410964581110457948501282474493) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-361551608798991798055777340700097783862477578106374630835526372410964581110457948501282474493 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH2)) = N3.frac (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH2)) = q11EdgeS000G032082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E0AtanDown ^ 2) 1 4 q11EdgeS000G032082E0AtanH2 q11EdgeS000G032082E0AtanH1 q11EdgeS000G032082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e1929571e25cf79 : q11EdgeS000G032082E0AtanH0 = N3.frac (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanH0_exact : hsum (-q11EdgeS000G032082E0AtanDown ^ 2) 0 6 = q11EdgeS000G032082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge8 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (-170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E0AtanH0 = N3.frac (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e1929571e25cf79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E0AtanH1 = N3.frac (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb224e729af645b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-170151267933299593161 : Int) * (3211239598414034203207720780771952691500136165341115705910661463896652240731460078337466478633481 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-182132163102589240333146765905693864797119005900642783481088118000779267695331055037869966358461958180843372177741147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH1) = N3.frac (-182132163102589240333146765905693864797119005900642783481088118000779267695331055037869966358461958180843372177741147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-182132163102589240333146765905693864797119005900642783481088118000779267695331055037869966358461958180843372177741147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH1)) = N3.frac (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082E0AtanDown ^ 2)) * q11EdgeS000G032082E0AtanH1)) = q11EdgeS000G032082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E0AtanDown ^ 2) 0 5 q11EdgeS000G032082E0AtanH1 q11EdgeS000G032082E0AtanH0 q11EdgeS000G032082E0AtanH1_exact hBridge33
theorem q11EdgeS000G032082E0AtanP0_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_387fe007237e2f88 : q11EdgeS000G032082E0AtanP1 = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanP1_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP1 = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_387fe007237e2f88
  have hBridge2 : q11EdgeS000G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge10 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (170151267933299593161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0AtanP0 * (q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170151267933299593161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (170151267933299593161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E0AtanP0 * (q11EdgeS000G032082E0AtanDown ^ 2)) = q11EdgeS000G032082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0AtanDown ^ 2) 0 q11EdgeS000G032082E0AtanP0 q11EdgeS000G032082E0AtanP1 q11EdgeS000G032082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9f6c5385c05d0bd : q11EdgeS000G032082E0AtanP2 = N3.frac (28951453979309506404905500568488117971921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanP2_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP2 = N3.frac (28951453979309506404905500568488117971921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a9f6c5385c05d0bd
  have hBridge2 : q11EdgeS000G032082E0AtanP1 = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_387fe007237e2f88
  have hBridge3 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge10 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170151267933299593161 : Int) * (170151267933299593161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (28951453979309506404905500568488117971921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0AtanP1 * (q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (28951453979309506404905500568488117971921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28951453979309506404905500568488117971921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (28951453979309506404905500568488117971921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E0AtanP1 * (q11EdgeS000G032082E0AtanDown ^ 2)) = q11EdgeS000G032082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0AtanDown ^ 2) 1 q11EdgeS000G032082E0AtanP1 q11EdgeS000G032082E0AtanP2 q11EdgeS000G032082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_01493f0385a5b3cb : q11EdgeS000G032082E0AtanP3 = N3.frac (4926126603092084520248262776395500962588843293963441721632281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanP3_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP3 = N3.frac (4926126603092084520248262776395500962588843293963441721632281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_01493f0385a5b3cb
  have hBridge2 : q11EdgeS000G032082E0AtanP2 = N3.frac (28951453979309506404905500568488117971921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a9f6c5385c05d0bd
  have hBridge3 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge10 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28951453979309506404905500568488117971921 : Int) * (170151267933299593161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4926126603092084520248262776395500962588843293963441721632281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0AtanP2 * (q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (4926126603092084520248262776395500962588843293963441721632281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4926126603092084520248262776395500962588843293963441721632281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4926126603092084520248262776395500962588843293963441721632281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E0AtanP2 * (q11EdgeS000G032082E0AtanDown ^ 2)) = q11EdgeS000G032082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0AtanDown ^ 2) 2 q11EdgeS000G032082E0AtanP2 q11EdgeS000G032082E0AtanP3 q11EdgeS000G032082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_16fdd14fa6517bb7 : q11EdgeS000G032082E0AtanP4 = N3.frac (838186687516076253316750473319761697811152648947284388190057206256768270144430241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanP4_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP4 = N3.frac (838186687516076253316750473319761697811152648947284388190057206256768270144430241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_16fdd14fa6517bb7
  have hBridge2 : q11EdgeS000G032082E0AtanP3 = N3.frac (4926126603092084520248262776395500962588843293963441721632281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_01493f0385a5b3cb
  have hBridge3 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge10 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4926126603092084520248262776395500962588843293963441721632281 : Int) * (170151267933299593161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (838186687516076253316750473319761697811152648947284388190057206256768270144430241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0AtanP3 * (q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (838186687516076253316750473319761697811152648947284388190057206256768270144430241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (838186687516076253316750473319761697811152648947284388190057206256768270144430241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (838186687516076253316750473319761697811152648947284388190057206256768270144430241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E0AtanP3 * (q11EdgeS000G032082E0AtanDown ^ 2)) = q11EdgeS000G032082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0AtanDown ^ 2) 3 q11EdgeS000G032082E0AtanP3 q11EdgeS000G032082E0AtanP4 q11EdgeS000G032082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af51f5df0737e94e : q11EdgeS000G032082E0AtanP5 = N3.frac (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanP5_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP5 = N3.frac (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af51f5df0737e94e
  have hBridge2 : q11EdgeS000G032082E0AtanP4 = N3.frac (838186687516076253316750473319761697811152648947284388190057206256768270144430241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_16fdd14fa6517bb7
  have hBridge3 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge10 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (838186687516076253316750473319761697811152648947284388190057206256768270144430241 : Int) * (170151267933299593161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0AtanP4 * (q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E0AtanP4 * (q11EdgeS000G032082E0AtanDown ^ 2)) = q11EdgeS000G032082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0AtanDown ^ 2) 4 q11EdgeS000G032082E0AtanP4 q11EdgeS000G032082E0AtanP5 q11EdgeS000G032082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5def41efba68d6fd : q11EdgeS000G032082E0AtanP6 = N3.frac (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanP6_exact : (q11EdgeS000G032082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G032082E0AtanP6 = N3.frac (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5def41efba68d6fd
  have hBridge2 : q11EdgeS000G032082E0AtanP5 = N3.frac (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af51f5df0737e94e
  have hBridge3 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13044204381 : Int) * (13044204381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170151267933299593161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E0AtanDown ^ 2) = (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanDown) := pow_two q11EdgeS000G032082E0AtanDown
  have hBridge10 : (q11EdgeS000G032082E0AtanDown ^ 2) = N3.frac (170151267933299593161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142618527645672751822178250225783542636526527577406046330826044880616632235231168727715833635445181801 : Int) * (170151267933299593161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E0AtanP5 * (q11EdgeS000G032082E0AtanDown ^ 2)) = N3.frac (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E0AtanP5 * (q11EdgeS000G032082E0AtanDown ^ 2)) = q11EdgeS000G032082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E0AtanDown ^ 2) 5 q11EdgeS000G032082E0AtanP5 q11EdgeS000G032082E0AtanP6 q11EdgeS000G032082E0AtanP5_exact hBridge19
def q11EdgeS000G032082E0AtanSeries : QI := ⟨((3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Rat) / (385 * 2 ^ 507)), ((3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G032082E0AtanShifted : QI := ⟨((3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Rat) / (385 * 2 ^ 507)), ((3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G032082E0AtanPositive : QI := ⟨((4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363 : Rat) / (7343292236328125 * 2 ^ 507)), ((4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS000G032082E0AtanValue : QI := ⟨((850512655771 : Rat) / 549755813888), ((212628163943 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_1b46a4040e69dcc4 : q11EdgeS000G032082E0AtanSeries.lo = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e938383e398e2131 : q11EdgeS000G032082E0AtanSeries.hi = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanSeries_exact : atser q11EdgeS000G032082E0AtanRatio = q11EdgeS000G032082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082E0AtanRatio q11EdgeS000G032082E0AtanDown q11EdgeS000G032082E0AtanUp q11EdgeS000G032082E0AtanH0 q11EdgeS000G032082E0AtanP6 q11EdgeS000G032082E0AtanSeries
    q11EdgeS000G032082E0AtanDown_exact q11EdgeS000G032082E0AtanUp_exact q11EdgeS000G032082E0AtanH0_exact q11EdgeS000G032082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0AtanDown = N3.frac (13044204381) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082E0AtanUp = N3.frac (26088408763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082E0AtanH0 = N3.frac (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e1929571e25cf79
  have hBridge7 : q11EdgeS000G032082E0AtanP6 = N3.frac (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5def41efba68d6fd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13044204381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13044204381 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13044204381 : Int) * (970683300516057378550222401301632950292367656618367963114764861362613805181995938410209650554005859431294470308982205093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (12661791361155095218132186475583100632657657417324019029531662210371064627166071922134662898885042308693361498105500103325151112433 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanH0) = N3.frac (12661791361155095218132186475583100632657657417324019029531662210371064627166071922134662898885042308693361498105500103325151112433) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13044204381 : Int) * (24266723309691559618847398413542388199900145881525584842827862669297248216239855076862834933395947309264439630990981262961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (316540098508793461738891924556382069886340186670335140770402402659713519373520352940419283174283259099152365322082581161804789232141 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) = N3.frac (316540098508793461738891924556382069886340186670335140770402402659713519373520352940419283174283259099152365322082581161804789232141) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (316540098508793461738891924556382069886340186670335140770402402659713519373520352940419283174283259099152365322082581161804789232141 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (24349238346830266287607071119721697683564629743871933905415569435362578413347719456955329474944866084550181947852506243215753017857 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) / (13 : Rat)) = N3.frac (24349238346830266287607071119721697683564629743871933905415569435362578413347719456955329474944866084550181947852506243215753017857) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((12661791361155095218132186475583100632657657417324019029531662210371064627166071922134662898885042308693361498105500103325151112433 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (24349238346830266287607071119721697683564629743871933905415569435362578413347719456955329474944866084550181947852506243215753017857 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanH0) - ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) / (13 : Rat))) = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((12661791361155095218132186475583100632657657417324019029531662210371064627166071922134662898885042308693361498105500103325151112433 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (24349238346830266287607071119721697683564629743871933905415569435362578413347719456955329474944866084550181947852506243215753017857 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3826791624768463661812370012094034540509829689043715245908332111181821497479736475694176906139979406961502714695492797208744888686580097466792522990746497 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanH0) + ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) / (13 : Rat))) = N3.frac (3826791624768463661812370012094034540509829689043715245908332111181821497479736475694176906139979406961502714695492797208744888686580097466792522990746497) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26088408763 : Int) * 549755813888 - (13044204381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082E0AtanUp - q11EdgeS000G032082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((3826791624768463661812370012094034540509829689043715245908332111181821497479736475694176906139979406961502714695492797208744888686580097466792522990746497 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanH0) + ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G032082E0AtanUp - q11EdgeS000G032082E0AtanDown)) = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082E0AtanSeries.lo = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b46a4040e69dcc4
  have hBridge52 : q11EdgeS000G032082E0AtanSeries.hi = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e938383e398e2131
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanH0) - ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) / (13 : Rat))) = q11EdgeS000G032082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanH0) + ((q11EdgeS000G032082E0AtanDown * q11EdgeS000G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G032082E0AtanUp - q11EdgeS000G032082E0AtanDown)) = q11EdgeS000G032082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_10e39e43448f5c46 : q11EdgeS000G032082E0AtanShifted.lo = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_319a9cc7500558ce : q11EdgeS000G032082E0AtanShifted.hi = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanShifted_exact : atanS q11EdgeS000G032082E0AtanReduced = q11EdgeS000G032082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082E0AtanReduced q11EdgeS000G032082E0AtanRatio q11EdgeS000G032082E0AtanIndex q11EdgeS000G032082E0AtanSeries q11EdgeS000G032082E0AtanShifted
    q11EdgeS000G032082E0AtanIndex_exact q11EdgeS000G032082E0AtanRatio_exact q11EdgeS000G032082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0AtanSeries.lo = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b46a4040e69dcc4
  have hBridge5 : q11EdgeS000G032082E0AtanSeries.hi = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e938383e398e2131
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082E0AtanSeries.lo) = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082E0AtanSeries.hi) = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082E0AtanShifted.lo = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10e39e43448f5c46
  have hBridge17 : q11EdgeS000G032082E0AtanShifted.hi = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_319a9cc7500558ce
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082E0AtanSeries.lo) = q11EdgeS000G032082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082E0AtanSeries.hi) = q11EdgeS000G032082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dce642a6c694c82e : q11EdgeS000G032082E0AtanPositive.lo = N3.frac (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_574c9ba0cb124900 : q11EdgeS000G032082E0AtanPositive.hi = N3.frac (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E0AtanPositive_exact : atanP q11EdgeS000G032082E0AtanMagnitude = q11EdgeS000G032082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082E0AtanMagnitude q11EdgeS000G032082E0AtanReduced q11EdgeS000G032082E0AtanShifted q11EdgeS000G032082E0AtanPositive
    q11EdgeS000G032082E0AtanReduced_exact q11EdgeS000G032082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0AtanMagnitude = N3.frac (2868541040836724) (68062646484375) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt7 : (1 : Int) * 68062646484375 < (2868541040836724 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2800478394352348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082E0AtanShifted.lo = N3.frac (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10e39e43448f5c46
  have hBridge24 : q11EdgeS000G032082E0AtanShifted.hi = N3.frac (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_319a9cc7500558ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (3826791624915176697929515643085479234536974345746987985767464666489533341895723794962439816753543597596200518515870405665988730216700638315977824485243777 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082E0AtanShifted.hi) = N3.frac (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (3826791624768463661793621098566975235468372244281529538691987346279040108372566487228947720761701662979647110999785250323641248586733667659516393166996607 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082E0AtanShifted.lo) = N3.frac (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082E0AtanPositive.lo = N3.frac (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dce642a6c694c82e
  have hBridge46 : q11EdgeS000G032082E0AtanPositive.hi = N3.frac (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574c9ba0cb124900
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082E0AtanShifted.hi) = q11EdgeS000G032082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082E0AtanShifted.lo) = q11EdgeS000G032082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082E0AtanValue_exact : atanI q11EdgeS000G032082E0AtanArgument = q11EdgeS000G032082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082E0AtanArgument q11EdgeS000G032082E0AtanMagnitude q11EdgeS000G032082E0AtanPositive q11EdgeS000G032082E0AtanValue
    q11EdgeS000G032082E0AtanMagnitude_exact q11EdgeS000G032082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0AtanArgument = N3.frac (2868541040836724) (68062646484375) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt7 : (0 : Int) * 68062646484375 ≤ (2868541040836724 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2868541040836724 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082E0AtanPositive.lo = N3.frac (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dce642a6c694c82e
  have hBridge10 : q11EdgeS000G032082E0AtanPositive.hi = N3.frac (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574c9ba0cb124900
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1701025311542 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1226033740344107427654637608857107790785137116708052184589813621236964331346434642878483215865296783063297382859960381065971808890825183991396694882908596087190284402688 rfl
  have hInt13 : (4760028609628654609860745701166578269115488427868128784662486021280154131433636662300372352680905857083604417558147580950838515184370368148628205954372961353181479895363 : Int) * 1099511627776 < ((1701025311542 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1850761630847334515595064620827036920160681212702543381696971478169802054434326352312090479314080903711828040453297986459781715938681350006482902582691403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS000G032082E0AtanPositive.lo) = N3.frac (1701025311542) 1099511627776 := root129_rdn_cert (1701025311542 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1701025311544 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1226033757652162077227454703435536991700762806661659328196896107273719851277936212514567001765648167669726139975907182761312042726181264544065798369891001796497785225215 rfl
  have hInt17 : (4760028609631452938965025371696975939019050058932806573934444523484200464701837351632044629433872809311002167616611401211159673795648859591368313744960450116005350538941 : Int) * 1099511627776 ≤ (1701025311544 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1850761613539279866022247526248607719245055522748936238089888992133046534502824782676006693413729519105399283337351184764441482103325269453813799095708998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS000G032082E0AtanPositive.hi) = N3.frac (1701025311544) 1099511627776 := root129_rup_cert (1701025311544 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082E0AtanValue.lo = N3.frac (850512655771) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G032082E0AtanValue.hi = N3.frac (212628163943) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701025311542 : Int) * 549755813888 = (850512655771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082E0AtanPositive.lo) = q11EdgeS000G032082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701025311544 : Int) * 137438953472 = (212628163943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082E0AtanPositive.hi) = q11EdgeS000G032082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082E0 : EV := ⟨⟨((-226175600175 : Rat) / 1099511627776), ((-226175599915 : Rat) / 1099511627776)⟩, ⟨((965099671219 : Rat) / 1099511627776), ((1930199342653 : Rat) / 2199023255552)⟩, ⟨((850512655771 : Rat) / 549755813888), ((212628163943 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G032082E0AtU_exact : edge q11EdgeS000G032082E0U q11EdgeS000G032082Y = q11EdgeS000G032082E0 := by
  refine q11Edge082_exact q11EdgeS000G032082E0U q11EdgeS000G032082Y q11EdgeS000G032082E0LogArgument q11EdgeS000G032082E0AtanArgument q11EdgeS000G032082E0LogValue q11EdgeS000G032082E0AtanValue q11EdgeS000G032082E0
    q11EdgeS000G032082E0LogArgument_exact q11EdgeS000G032082E0AtanArgument_exact q11EdgeS000G032082E0LogValue_exact q11EdgeS000G032082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E0U = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge5 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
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
  have hInt17 : 0 < (2385667853775625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385667853775624 rfl
  have hInt18 : (0 : Int) * 2385667853775625 ≤ (5737082081673448 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737082081673448 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082E0LogValue.lo = N3.frac (965099671219) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G032082E0LogValue.hi = N3.frac (1930199342653) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965099671219 : Int) * (1099511627776 : Int) = (965099671219 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) = N3.frac (965099671219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930199342653 : Int) * (2199023255552 : Int) = (1930199342653 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) = N3.frac (1930199342653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082E0AtanValue.lo = N3.frac (850512655771) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G032082E0AtanValue.hi = N3.frac (212628163943) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965099671219 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134411956557 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134411956557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (327883693154714223902720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5737082081673448 : Int) * (-134411956557 : Int) * (327883693154714223902720000 : Int) = (-96391553440729327304549817 : Int) * 2385667853775625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) - (1 : Rat))) = N3.frac (-96391553440729327304549817) (327883693154714223902720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (850512655771 : Int) * (1049227818095085516488704 : Int) = (92621027552365596328125 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.lo) = N3.frac (92621027552365596328125) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (327883693154714223902720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-96391553440729327304549817 : Int) * 1049227818095085516488704 + (92621027552365596328125 : Int) * 327883693154714223902720000) * (655767386309428447805440000 : Int) = (-134894964661230156904021509 : Int) * 327883693154714223902720000 * 1049227818095085516488704 := rfl
  have hBridge57 : ((q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.lo)) = N3.frac (-134894964661230156904021509) (655767386309428447805440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930199342653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268823912899 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268823912899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5737082081673448 : Int) * (-268823912899 : Int) * (655767386309428447805440000 : Int) = (-192783106727274573664125719 : Int) * 2385667853775625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) - (1 : Rat))) = N3.frac (-192783106727274573664125719) (655767386309428447805440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (212628163943 : Int) * (262306954523771379122176 : Int) = (23155256888118624140625 : Int) * 3817068566041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.hi) = N3.frac (23155256888118624140625) (262306954523771379122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-192783106727274573664125719 : Int) * 262306954523771379122176 + (23155256888118624140625 : Int) * 655767386309428447805440000) * (655767386309428447805440000 : Int) = (-134894964506978013312563219 : Int) * 655767386309428447805440000 * 262306954523771379122176 := rfl
  have hBridge77 : ((q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.hi)) = N3.frac (-134894964506978013312563219) (655767386309428447805440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (655767386309428447805440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-226175600175 : Int) * 655767386309428447805440000 ≤ (-134894964661230156904021509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270891227493479668846166016 rfl
  have hInt80 : (-134894964661230156904021509 : Int) * 1099511627776 < ((-226175600175 : Int)+1) * 655767386309428447805440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384876158815948778959273983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.lo))) = N3.frac (-226175600175) 1099511627776 := root129_rdn_cert (-226175600175 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (655767386309428447805440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-226175599915 : Int)-1) * 655767386309428447805440000 < (-134894964506978013312563219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29163661533102854746669055 rfl
  have hInt84 : (-134894964506978013312563219 : Int) * 1099511627776 ≤ (-226175599915 : Int) * 655767386309428447805440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626603724776325593058770944 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.hi))) = N3.frac (-226175599915) 1099511627776 := root129_rup_cert (-226175599915 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082E0.g.lo = N3.frac (-226175600175) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-226175600175 : Int) * 1099511627776 = (-226175600175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.lo))) = q11EdgeS000G032082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082E0.g.hi = N3.frac (-226175599915) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-226175599915 : Int) * 1099511627776 = (-226175599915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E0AtanValue.hi))) = q11EdgeS000G032082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082E0.l.lo = N3.frac (965099671219) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965099671219 : Int) * 1099511627776 = (965099671219 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.lo) = q11EdgeS000G032082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082E0.l.hi = N3.frac (1930199342653) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930199342653 : Int) * 2199023255552 = (1930199342653 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E0LogValue.hi) = q11EdgeS000G032082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082E0.a.lo = N3.frac (850512655771) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850512655771 : Int) * 549755813888 = (850512655771 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G032082E0AtanValue.lo = q11EdgeS000G032082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082E0.a.hi = N3.frac (212628163943) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212628163943 : Int) * 137438953472 = (212628163943 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G032082E0AtanValue.hi = q11EdgeS000G032082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082E0_exact : edge (q11EdgeS000G032082X) q11EdgeS000G032082Y = q11EdgeS000G032082E0 := by
  rw [q11EdgeS000G032082E0U_exact]
  exact q11EdgeS000G032082E0AtU_exact

end Li2Lean.P0.Q11Data
end
